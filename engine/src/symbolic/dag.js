// 独立 SVG 中的交互视图。标签用 textContent 写入，所有依赖均来自本地快照。
(() => {
  const svg = document.documentElement, overview = document.getElementById('overview');
  const limit = Number(svg.dataset.limit);
  const nodes = [...document.getElementById('expressions').children].map((el,id) => ({
    id, label:el.dataset.label, kind:el.dataset.k, depth:+el.dataset.depth, bits:+el.dataset.bits,
    args:el.dataset.in ? el.dataset.in.split(' ').map(Number) : []
  }));
  const roots = [...overview.querySelectorAll('[data-name]')].map(el => {
    const d=el.dataset, value=+d.value, addr=d.addr==='' ? null : +d.addr;
    return {name:d.name, value, addr, depth:Math.max(nodes[value].depth, addr===null ? 0 : nodes[addr].depth)};
  });
  if (!roots.length) return;
  function add(parent,tag,attrs={},content) {
    const el=document.createElementNS(svg.namespaceURI,tag);
    for (const [key,val] of Object.entries(attrs)) el.setAttribute(key,val);
    if(content!==undefined) el.textContent=content;
    parent.appendChild(el);
    return el;
  }
  const box=(g,x,y,width,height,fill,stroke='none',rx=8)=>add(g,'rect',{x,y,width,height,rx,fill,stroke});
  const text=(g,x,y,label,cls='',style='')=>add(g,'text',{x,y,class:cls,style},label);
  const clip=(v,n)=>v.length<=n?v:v.slice(0,n-1)+'…';
  const colors={input:['#def3ed','#0a6b58'],const:['#f0eaff','#633cad'],op:['#e4efff','#235ca8'],
    memory:['#fcf0dc','#98550b'],ite:['#ffede7','#af4828'],root:['#173c5c','#fff']};
  const symbols={IntAdd:'+',IntSub:'−',IntMult:'×',IntAnd:'&',IntOr:'|',IntXor:'^',IntEqual:'==',IntNotEqual:'!=',IntLess:'<',
    IntSLess:'s<',IntLeft:'<<',IntRight:'>>',IntSRight:'s>>',BoolAnd:'&&',BoolOr:'||',BoolXor:'^^'};
  const opName=n=>n.label.replace(/\d+$/,'');
  // 自底向上形成短公式，长子式保留可定位的引用，防止共享子图指数展开。
  for(const n of [...nodes].sort((a,b)=>a.depth-b.depth)){
    const parts=n.args.map(i=>nodes[i].short), op=opName(n);
    let formula=n.label;
    if(n.args.length){
      if(symbols[op]) {
        let symbol=symbols[op], right=parts[1];
        if(op==='IntAdd' && nodes[n.args[1]].kind==='const') {
          const k=BigInt.asIntN(n.bits,BigInt(right));
          if(k<0n){symbol='−';right='0x'+(-k).toString(16)}
        }
        formula='('+parts[0]+' '+symbol+' '+right+')';
      } else if(n.kind==='memory') formula=n.label+'['+parts[0]+']';
      else if(n.label.startsWith('Extract')) formula=parts[0]+n.label.slice(8);
      else formula=n.label+'('+parts.join(', ')+')';
    }
    n.formula=formula;
    n.short=formula.length>66 ? n.label+'·n'+n.id : formula;
  }
  const H=+svg.getAttribute('height'), W=1152, G=H-274;
  const page=add(svg,'g',{id:'viewer'});
  box(page,20,98,292,H-117,'#fff','#d6e0ea',12);
  text(page,38,130,'状态绑定','title');
  text(page,294,129,'深度','sub','text-anchor:end');
  const list=add(page,'g',{});
  const header=add(page,'g',{});
  const frame=add(page,'svg',{x:338,y:230,width:W,height:G,overflow:'hidden',id:'frame',style:'cursor:grab;touch-action:none'});
  box(frame,0,0,W,G,'#fff','#d6e0ea');
  box(frame,0,0,W,G,'url(#dots)');
  const panel=add(frame,'g',{id:'graph'});
  const hint=text(page,341,H-18,'点击运算节点继续追踪　·　滚轮缩放　·　拖动画布　·　悬停查看输入顺序和共享关系','sub');
  const trail=[];
  let selected=roots.findIndex(r=>r.name==='R10' && r.depth>0 && r.depth<=limit);
  if(selected<0) selected=roots.findIndex(r=>r.depth>0 && r.depth<=limit);
  if(selected<0) selected=0;
  let focus=null, levels=Math.min(4,limit), scale=1, tx=0, ty=0, totalW=1,totalH=1;
  function button(parent,x,y,w,label,action,on=false){
    const g=add(parent,'g',{class:'click',role:'button','aria-label':label});
    box(g,x,y,w,32,on?'#173c5c':'#fff','#cbd8e5',7);
    text(g,x+w/2,y+21,label,'','font-size:14px;text-anchor:middle;fill:'+(on?'white':'#264567'));
    g.onclick=action;
  }
  function transform(){panel.setAttribute('transform','translate('+tx+' '+ty+') scale('+scale+')')}
  function fit(){
    scale=Math.min(1.16,(W-50)/totalW,(G-50)/totalH);
    tx=(W-totalW*scale)/2; ty=(G-totalH*scale)/2; transform();
  }
  function zoom(x,y,k){
    const next=Math.min(5,Math.max(Math.min(scale,0.01),scale*k));
    tx=x-(x-tx)*next/scale;ty=y-(y-ty)*next/scale;scale=next;transform();
  }
  function point(e){return new DOMPoint(e.clientX,e.clientY).matrixTransform(frame.getScreenCTM().inverse())}
  frame.addEventListener('wheel',e=>{e.preventDefault();const p=point(e);zoom(p.x,p.y,Math.exp(-e.deltaY/500))},{passive:false});
  let start=null,dragged=false;
  frame.onpointerdown=e=>{const p=point(e);start=[p.x-tx,p.y-ty];dragged=false};
  svg.onpointermove=e=>{
    if(!start)return;
    const p=point(e),x=p.x-start[0],y=p.y-start[1];
    if(!dragged && Math.abs(x-tx)+Math.abs(y-ty)<4)return;
    dragged=true; tx=x;ty=y;transform();
  };
  svg.onpointerup=svg.onpointercancel=()=>{start=null};
  const reset=()=>{focus=null;trail.length=0;levels=Math.min(4,limit);draw()};
  const rootLabel=r=>r.addr===null?r.name:r.name+'['+nodes[r.addr].short+']';
  function draw(){
    const r=roots[selected], label=rootLabel(r);
    list.replaceChildren();header.replaceChildren();panel.replaceChildren();
    roots.forEach((b,i)=>{
      const row=add(list,'g',{class:'click','data-binding':i}), y=146+i*32;
      const name=rootLabel(b);
      box(row,28,y,276,30,i===selected?'#d9f1ef':i%2?'#f5f8fb':'#fff');
      text(row,40,y+20,clip(name,24),'mono','font-size:14px;font-weight:'+(i===selected?700:500));
      text(row,293,y+20,(b.depth>limit?'▸ ':'')+b.depth,'mono','text-anchor:end;font-size:13px;fill:'+(b.depth>limit?'#a35818':'#397587'));
      add(row,'title',{},name+' = '+nodes[b.value].formula);
      row.onclick=()=>{selected=i;reset()};
    });
    const root={id:-1,kind:'root',label:r.name,bits:nodes[r.value].bits,depth:r.depth,
      args:r.addr===null?[r.value]:[r.addr,r.value],formula:label+' = '+nodes[r.value].formula};
    const get=i=>i===-1?root:nodes[i];
    const current=focus===null?root:get(focus);
    const description=focus===null ? root.formula : 'n'+focus+' = '+current.formula;
    text(header,339,124,clip(focus===null ? label : r.name+'   /   n'+focus+'   '+current.label,47),'title');
    const formula=text(header,340,155,clip(description,108),'mono','font-size:16px;fill:#24547b');
    add(formula,'title',{},description);
    button(header,339,175,74,'返回',()=>{if(trail.length){focus=trail.pop();draw()}});
    button(header,421,175,74,'根节点',reset);
    button(header,508,175,40,'−',()=>{levels=Math.max(0,levels-1);draw()});
    text(header,562,196,levels+' 层','sub');
    button(header,619,175,40,'+',()=>{levels=Math.min(limit,levels+1);draw()});
    button(header,669,175,95,'展开至阈值',()=>{levels=Math.min(limit,current.depth);draw()});
    button(header,773,175,70,'适配',fit);
    button(header,852,175,66,'原寸',()=>{scale=1;tx=20;ty=G/2-totalH/2;transform()});
    let lx=942;
    for(const [kind,tag] of [['input','输入'],['const','常量'],['op','运算'],['memory','内存'],['ite','条件']]){
      add(header,'circle',{cx:lx,cy:191,r:5,fill:colors[kind][1]});text(header,lx+10,196,tag,'sub');lx+=76;
    }
    // 按最短依赖距离取局部图，再按拓扑层次排版。共享节点只有一个图元。
    const dist=new Map([[current.id,0]]), queue=[current.id], edges=[];
    for(let j=0;j<queue.length;j++){
      const i=queue[j], n=get(i), d=dist.get(i);
      if(i!==-1 && d>=levels+(focus===null?1:0)) continue;
      n.args.forEach((a,k)=>{
        edges.push([a,i,k]);
        if(!dist.has(a)){queue.push(a);dist.set(a,d+1)}
      });
    }
    const rank=new Map([[current.id,0]]), layers=[], pos=new Map(), outgoing=new Map();
    for(const [a,b,k] of edges){
      if(!outgoing.has(b)) outgoing.set(b,[]);
      outgoing.get(b).push(a);
    }
    const ordered=queue.slice().sort((a,b)=>(b===-1?Infinity:get(b).depth)-(a===-1?Infinity:get(a).depth));
    for(const i of ordered){
      const r=rank.get(i);
      for(const a of outgoing.get(i)||[]) rank.set(a,Math.max(rank.get(a)||0,r+1));
    }
    for(const i of queue)(layers[rank.get(i)]??=[]).push(i);
    const w=177,h=66,dx=235,dy=99;
    totalW=(layers.length-1)*dx+w;
    totalH=(Math.max(...layers.map(l=>l.length))-1)*dy+h;
    layers.forEach((layer,j)=>layer.forEach((i,k)=>pos.set(i,[j*dx,(totalH-(layer.length-1)*dy-h)/2+k*dy])));
    const edgeGroup=add(panel,'g',{}), nodeGroup=add(panel,'g',{});
    const paths=[];
    for(const [a,b,k] of edges){
      const [x,y]=pos.get(a),[u,v]=pos.get(b), end=u+w, dest=get(b);
      const y0=y+h/2, y1=v+(k+1)*h/(dest.args.length+1);
      const group=add(edgeGroup,'g',{'data-from':a,'data-to':b});
      const gap=(x-end)*0.5;
      const path=add(group,'path',{d:'M'+x+' '+y0+' C'+(x-gap)+' '+y0+' '+(end+gap)+' '+y1+' '+(end+2)+' '+y1,
          stroke:'#7690aa','stroke-width':1.6,fill:'none','marker-end':'url(#tip)'});
      const tags=b===-1?(r.addr===null?['值']:['地址','值']):dest.kind==='ite'?['条件','真','假']:dest.label==='Concat'?['高','低']:dest.kind==='memory'?['地址']:[];
      const role=tags[k]||(dest.args.length>1?String(k+1):'');
      if(role){
        box(group,end+11,y1-9,role.length>1?29:16,17,'#fff','none',3);
        text(group,end+14,y1+3,role,'','font-size:11px;fill:#496682');
      }
      paths.push([a,b,path]);
    }
    for(const i of queue){
      const n=get(i),[x,y]=pos.get(i),[fill,ink]=colors[n.kind];
      const folded=n.args.length && !outgoing.has(i);
      const g=add(nodeGroup,'g',{transform:'translate('+x+' '+y+')','data-node':i,class:n.args.length&&i!==current.id?'click':''});
      const body=box(g,0,0,w,h,fill,folded?'#b06b29':ink,10);
      if(folded)body.setAttribute('stroke-dasharray','5 3');
      const title=opName(n), sign=symbols[title];
      const label=n.kind==='op'&&sign?sign+'  '+n.label:n.label;
      text(g,11,26,clip(label,20),'mono','font-size:'+(label.length>16?13:16)+'px;fill:'+ink+';font-weight:700');
      text(g,11,49,(i===-1?'输出':'n'+i)+'  ·  '+n.bits+' bit'+(folded?'  ·  展开':''),'','font-size:12px;fill:'+ink);
      add(g,'title',{},n.formula+'  /  深度 '+n.depth);
      g.onmouseenter=()=>{
        hint.textContent=clip(n.formula+'    ·    深度 '+n.depth+'    ·    '+n.bits+' bit',140);
        for(const [a,b,p] of paths)if(a===i||b===i){p.setAttribute('stroke','#077871');p.setAttribute('stroke-width','3')}
      };
      g.onmouseleave=()=>{
        hint.textContent='点击运算节点继续追踪　·　滚轮缩放　·　拖动画布　·　悬停查看输入顺序和共享关系';
        for(const [a,b,p] of paths)if(a===i||b===i){p.setAttribute('stroke','#7690aa');p.setAttribute('stroke-width','1.6')}
      };
      if(n.args.length&&i!==current.id)g.onclick=()=>{if(!dragged){trail.push(focus);focus=i;draw()}};
    }
    text(header,1488,124,'当前 '+queue.length+' 个节点   /   深度 '+current.depth,'sub','text-anchor:end');
    fit();
  }
  draw();
  overview.setAttribute('display','none');
})();
