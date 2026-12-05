/* Typed SAT visuals. No dynamic code evaluation; all labels escaped. */
(function(){'use strict';
const types=['TABLE','DATA_CHART','FUNCTION_GRAPH','MAPPING','GEOMETRY_2D','VENN'];
const esc=x=>String(x??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fail=m=>{throw Error(m);};
const arr=(a,max=100)=>Array.isArray(a)&&a.length>0&&a.length<=max?a:fail('Invalid or oversized array');
const num=n=>typeof n==='number'&&Number.isFinite(n)&&Math.abs(n)<=1e6?n:fail('Invalid numeric value');
const str=s=>typeof s==='string'&&s.length<=1000?s:fail('Invalid label');
const text=(x,y,s,extra='')=>`<text x="${x}" y="${y}" ${extra}>${esc(s)}</text>`;
const line=(x1,y1,x2,y2,cls='math-line',extra='')=>`<line class="${cls}" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" ${extra}/>`;
/* Collision-aware label layout (SVG user units, 12px text). Width is a
   conservative estimate so layout is identical at every viewport and zoom. */
const VW=520,FS=12;
const tw=s=>String(s).length*FS*0.62;
const box=(x,y,s,anchor)=>{const w=tw(s),l=anchor==='end'?x-w:anchor==='middle'?x-w/2:x;return {l,r:l+w,t:y-FS*0.85,b:y+FS*0.3};};
const hit=(a,b,pad=2)=>a.l<b.r+pad&&b.l<a.r+pad&&a.t<b.b+pad&&b.t<a.b+pad;
function layout(H){
 const used=[],markers=[],leaders=[];
 const inside=b=>b.l>=4&&b.r<=VW-4&&b.t>=4&&b.b<=H-4;
 return {
  reserve(x,y,s,anchor){used.push(box(x,y,s,anchor));},
  block(b){used.push(b);},
  /* Place a label for a marker at (px,py): try the eight compass positions at
     growing distance; beyond the first ring a leader line keeps the link. */
  marker(x,y){markers.push([x,y]);used.push({l:x-4,r:x+4,t:y-4,b:y+4});},
  /* Place a label for a marker at (px,py): score every compass position on six
     rings. A label must be nearer its own marker than any other marker, and a
     leader line (rings 2+) must not cross an earlier leader. */
  point(px,py,s){
   const dirs=[[1,-1,'start'],[-1,-1,'end'],[1,1,'start'],[-1,1,'end'],[0,-1,'middle'],[0,1,'middle'],[1,0,'start'],[-1,0,'end']];
   const dist=(b,x,y)=>Math.hypot(Math.max(b.l-x,0,x-b.r),Math.max(b.t-y,0,y-b.b));
   const cross=(a,b,c,d)=>{const o=(p,q,r)=>Math.sign((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]));return o(a,b,c)*o(a,b,d)<0&&o(c,d,a)*o(c,d,b)<0;};
   let best=null;
   for(let ring=1;ring<=6;ring++){const d=ring===1?7:7+(ring-1)*14;
    dirs.forEach(([dx,dy,an],k)=>{const x=px+dx*d,y=dy<0?py-d:dy>0?py+d+FS*0.85:py+FS*0.35;const b=box(x,y,s,an);
     if(!inside(b)||used.some(u=>hit(u,b)))return;const own=dist(b,px,py);
     if(markers.some(([mx,my])=>(mx!==px||my!==py)&&dist(b,mx,my)<=own+1))return;
     const end=[Math.max(b.l,Math.min(px,b.r)),Math.max(b.t,Math.min(py,b.b))];
     if(ring>1&&leaders.some(([a,c])=>cross(a,c,[px,py],end)))return;
     const score=ring*10+k;if(!best||score<best.score)best={score,x,y,an,b,ring,end};});
    if(best)break;}
   if(best){used.push(best.b);let lead='';if(best.ring>1){leaders.push([[px,py],best.end]);lead=line(px.toFixed(1),py.toFixed(1),best.end[0].toFixed(1),best.end[1].toFixed(1),'math-leader');}return lead+text(+best.x.toFixed(1),+best.y.toFixed(1),s,`text-anchor="${best.an}" class="math-point-label"`);}
   return null;
  }
 };
}
function compile(source){
 str(source);if(source.length>200)fail('Expression too long');
 const tokens=source.match(/(?:\d+(?:\.\d*)?|\.\d+)|[A-Za-z]+|[^\s]/g)||[];let i=0,depth=0;
 function take(s){if(tokens[i]===s){i++;return true;}return false;}
 function atom(){if(++depth>32)fail('Expression nesting');let f,t=tokens[i++];if(t==='('){f=sum();if(!take(')'))fail('Missing parenthesis');}else if(t==='x')f=x=>x;else if(t==='abs'){if(!take('('))fail('Invalid abs');const a=sum();if(!take(')'))fail('Missing parenthesis');f=x=>Math.abs(a(x));}else if(/^(?:\d+(?:\.\d*)?|\.\d+)$/.test(t||'')){const n=Number(t);f=()=>n;}else fail('Unsupported expression token');depth--;return f;}
 function power(){let a=atom();if(take('^')){const b=unary(),prev=a;a=x=>Math.pow(prev(x),b(x));}return a;}
 function unary(){if(take('+'))return unary();if(take('-')){const a=unary();return x=>-a(x);}return power();}
 function product(){let a=unary();while(tokens[i]==='*'||tokens[i]==='/'){const op=tokens[i++],b=unary(),prev=a;a=op==='*'?x=>prev(x)*b(x):x=>prev(x)/b(x);}return a;}
 function sum(){let a=product();while(tokens[i]==='+'||tokens[i]==='-'){const op=tokens[i++],b=product(),prev=a;a=op==='+'?x=>prev(x)+b(x):x=>prev(x)-b(x);}return a;}
 const f=sum();if(i!==tokens.length)fail('Unsupported expression');return f;
}
function frame(a,equal=false,L=null){
 let [xmin,xmax,ymin,ymax]=[a.xMin,a.xMax,a.yMin,a.yMax].map(num);if(xmax<=xmin||ymax<=ymin)fail('Invalid domain');
 if(equal){const scale=Math.max((xmax-xmin)/420,(ymax-ymin)/200),cx=(xmin+xmax)/2,cy=(ymin+ymax)/2;xmin=cx-scale*210;xmax=cx+scale*210;ymin=cy-scale*100;ymax=cy+scale*100;}
 const sx=x=>60+(x-xmin)/(xmax-xmin)*420,sy=y=>250-(y-ymin)/(ymax-ymin)*200;let body='';
 for(let i=0;i<=5;i++){const x=xmin+(xmax-xmin)*i/5,y=ymin+(ymax-ymin)*i/5;const xt=Number(x.toPrecision(3)),yt=Number(y.toPrecision(3));if(L){L.reserve(sx(x),270,xt,'middle');L.reserve(52,sy(y)+4,yt,'end');}body+=line(sx(x),50,sx(x),250,'math-grid')+text(sx(x),270,xt,'text-anchor="middle"')+line(60,sy(y),480,sy(y),'math-grid')+text(52,sy(y)+4,yt,'text-anchor="end"');}
 if(ymin<=0&&ymax>=0){body+=line(60,sy(0),480,sy(0),'math-axis');if(L)L.block({l:60,r:480,t:sy(0)-1,b:sy(0)+1});}if(xmin<=0&&xmax>=0){body+=line(sx(0),50,sx(0),250,'math-axis');if(L)L.block({l:sx(0)-1,r:sx(0)+1,t:50,b:250});}return {sx,sy,body,xmin,xmax,ymin,ymax};
}
function render(v,id){
 const type=v?.type;if(!types.includes(type))return '';
 try{
 if(JSON.stringify(v).length>50000)fail('Visual too large');const d=v.data;if(!d||typeof d!=='object'||Array.isArray(d))fail('Missing visual data');str(v.alt);const scope=String(id||v.id).replace(/[^A-Za-z0-9_-]/g,'_');let body='',html='',legend='',H=310,L=null;
 if(type==='TABLE'){
 const headers=arr(d.headers||d.columns,80),rows=arr(d.rows,500);headers.forEach(str);
 html='<div class="sat-table-scroll" tabindex="0" role="region" aria-label="Scrollable data table"><table><thead><tr>'+headers.map(h=>'<th scope="col">'+esc(h)+'</th>').join('')+'</tr></thead><tbody>'+rows.map(r=>{if(!Array.isArray(r)||r.length!==headers.length)fail('Table row width');return '<tr>'+r.map(c=>{if(!['string','number'].includes(typeof c))fail('Invalid cell');if(typeof c==='number')num(c);else str(c);return '<td>'+esc(c)+'</td>';}).join('')+'</tr>';}).join('')+'</tbody></table></div>';
 }else if(type==='DATA_CHART'){
 const bars=arr(d.bars||d.labels?.map((label,i)=>({label,value:d.values?.[i]})),80);bars.forEach(b=>{str(b.label);num(b.value);});const lo=Math.min(0,...bars.map(b=>b.value)),hi=Math.max(0,...bars.map(b=>b.value));
 /* Bands: value labels stay inside 52..242, category labels start at 262, so a
    negative bar's value can never meet its category label. Long category
    labels are rotated and the canvas grows to fit them. */
 const sy=y=>225-(y-lo)/(hi-lo||1)*155,zero=sy(0),w=400/bars.length;
 const rotate=bars.some(b=>tw(b.label)>w*0.92),maxw=Math.max(...bars.map(b=>tw(b.label)));
 const catBottom=rotate?262+Math.min(maxw,260)*0.5+6:266;H=Math.max(310,Math.ceil(catBottom+30));
 body=line(60,zero,480,zero,'math-axis',`data-zero="${zero}"`);
 bars.forEach((b,i)=>{const x=65+i*w,y=sy(b.value),cx=+(x+w*.325).toFixed(2);body+=`<rect class="math-bar" data-value="${b.value}" x="${x}" y="${Math.min(y,zero)}" width="${w*.65}" height="${Math.abs(y-zero)}"/>`+text(cx,b.value>=0?y-6:y+15,b.value,'text-anchor="middle"')+(rotate?text(cx,262,b.label,`text-anchor="end" transform="rotate(-30 ${cx} 262)"`):text(cx,262,b.label,'text-anchor="middle"'));});body+=text(270,H-12,d.xLabel||d.axes?.xLabel||'','text-anchor="middle"')+text(12,32,d.yLabel||d.axes?.yLabel||'');
 }else if(type==='FUNCTION_GRAPH'||type==='GEOMETRY_2D'){
 let f;
 L=layout(H);if(type==='FUNCTION_GRAPH')f=frame(d.axes||{},false,L);else{const ps=arr(d.points);ps.forEach(p=>{str(p.id);num(p.x);num(p.y);});const xs=ps.map(p=>p.x),ys=ps.map(p=>p.y),pad=Math.max(Math.max(...xs)-Math.min(...xs),Math.max(...ys)-Math.min(...ys),1)*.1;f=frame({xMin:Math.min(...xs)-pad,xMax:Math.max(...xs)+pad,yMin:Math.min(...ys)-pad,yMax:Math.max(...ys)+pad},true,L);}
 body=(type==='FUNCTION_GRAPH'?f.body:'')+`<defs><clipPath id="clip-${scope}"><rect x="60" y="50" width="420" height="200"/></clipPath></defs><g clip-path="url(#clip-${scope})">`;
 if(type==='FUNCTION_GRAPH'){
 arr(d.curves,12).forEach((c,k)=>{const fn=compile(c.expression);let path='',drawing=false;for(let j=0;j<=600;j++){const x=f.xmin+(f.xmax-f.xmin)*j/600,y=fn(x);if(!Number.isFinite(y)||y<f.ymin||y>f.ymax){drawing=false;continue;}path+=(drawing?'L':'M')+f.sx(x).toFixed(3)+','+f.sy(y).toFixed(3);drawing=true;if(j%4===0)L.block({l:f.sx(x)-2,r:f.sx(x)+2,t:f.sy(y)-2,b:f.sy(y)+2});}body+=`<path class="math-line" data-expression="${esc(c.expression)}" stroke-dasharray="${k%2?'6 3':'none'}" fill="none" d="${path}"/>`;legend+=`<li>${esc(c.label||c.expression)}</li>`;});
 }else{
 const ids=new Map(d.points.map(p=>[p.id,p]));if(ids.size!==d.points.length)fail('Duplicate geometry point');arr(d.segments).forEach(s=>{if(!Array.isArray(s)||s.length!==2||!ids.has(s[0])||!ids.has(s[1]))fail('Invalid segment');const a=ids.get(s[0]),b=ids.get(s[1]);for(let t=0;t<=40;t++){const X=f.sx(a.x+(b.x-a.x)*t/40),Y=f.sy(a.y+(b.y-a.y)*t/40);L.block({l:X-2,r:X+2,t:Y-2,b:Y+2});}body+=line(f.sx(a.x),f.sy(a.y),f.sx(b.x),f.sy(b.y),'math-line',`data-from="${esc(s[0])}" data-to="${esc(s[1])}"`);});}
 body+='</g>';
 if(d.points){if(!Array.isArray(d.points)||d.points.length>100)fail('Too many points');d.points.forEach(p=>{num(p.x);num(p.y);L.marker(f.sx(p.x),f.sy(p.y));});
 const extra=[];let labels='';d.points.forEach((p,k)=>{const s=String(p.label||p.id||'');body+=`<circle class="math-point" data-x="${p.x}" data-y="${p.y}" cx="${f.sx(p.x)}" cy="${f.sy(p.y)}" r="3"/>`;if(!s)return;const t=L.point(f.sx(p.x),f.sy(p.y),s);if(t)labels+=t;else{const n=extra.length+1;extra.push(s);labels+=text(f.sx(p.x)+5,f.sy(p.y)-7,n,'class="math-point-label"');legend+=`<li>Point ${n}: ${esc(s)} (${p.x}, ${p.y})</li>`;}});body+=labels;}
 }else if(type==='MAPPING'){
 const left=arr(d.left?.elements,20),right=arr(d.right?.elements,20);if(new Set(left).size!==left.length||new Set(right).size!==right.length)fail('Duplicate mapping elements');const pos=(a,x)=>a.map((v,i)=>({v,x,y:80+i*150/Math.max(1,a.length-1)}));const l=pos(left,120),r=pos(right,400);body=`<defs><marker id="arrow-${scope}" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path d="M0 0L8 4L0 8Z" fill="currentColor"/></marker></defs>`+text(120,30,d.left.label||'','text-anchor="middle"')+text(400,30,d.right.label||'','text-anchor="middle"');
 for(const p of [...l,...r]){if(!['string','number'].includes(typeof p.v))fail('Invalid mapping value');if(typeof p.v==='number')num(p.v);else str(p.v);body+=`<circle cx="${p.x}" cy="${p.y}" r="20" class="math-shape"/>`+text(p.x,p.y+4,p.v,'text-anchor="middle"');}
 arr(d.arrows,200).forEach(a=>{const from=l.find(p=>p.v===a[0]),to=r.find(p=>p.v===a[1]);if(!from||!to)fail('Unknown mapping endpoint');body+=line(from.x+22,from.y,to.x-24,to.y,'math-line',`marker-end="url(#arrow-${scope})" data-from="${esc(a[0])}" data-to="${esc(a[1])}"`);});
 }else if(type==='VENN'){
 if(!Array.isArray(d.sets)||d.sets.length!==2)fail('Expected two sets');const [a,b]=d.sets;const rg=d.regions,values=[rg?.[a.id+'_only'],rg?.intersection,rg?.[b.id+'_only'],rg?.outside];values.forEach(n=>{num(n);if(!Number.isInteger(n)||n<0)fail('Invalid region count');});num(d.universe?.total);if(values.reduce((s,n)=>s+n,0)!==d.universe.total)fail('Venn total mismatch');body=`<rect x="20" y="20" width="480" height="260" class="math-shape"/><circle cx="210" cy="155" r="80" class="math-shape"/><circle cx="310" cy="155" r="80" class="math-shape"/>`+text(30,42,d.universe.label)+text(490,42,'Total = '+d.universe.total,'text-anchor="end"')+text(175,72,a.id,'text-anchor="middle"')+text(345,72,b.id,'text-anchor="middle"');legend='<li>'+esc(a.id)+': '+esc(a.label)+'</li><li>'+esc(b.id)+': '+esc(b.label)+'</li>';[[175,160],[260,160],[345,160],[450,250]].forEach((p,i)=>body+=text(p[0],p[1],values[i],`text-anchor="middle" data-region="${['leftOnly','intersection','rightOnly','outside'][i]}"`));
 }
 if(!html)html=`<div class="sat-svg-scroll" tabindex="0" role="region" aria-label="Scrollable diagram"><svg viewBox="0 0 520 ${H}" role="img" aria-labelledby="title-${scope}"><title id="title-${scope}">${esc(v.alt)}</title>${body}</svg></div>`;
 return `<figure class="practice-media practice-math-visual sat-visual" data-visual-type="${type}" data-visual-id="${esc(v.id)}">${html}${legend?'<ul class="sat-legend">'+legend+'</ul>':''}<figcaption>${esc(v.alt)}</figcaption></figure>`;
 }catch(e){return `<div class="practice-visual-error" role="alert">Diagram unavailable: ${esc(e.message)}. ${esc(v?.alt||'')}</div>`;}
}
window.DynancaSATVisuals={render,compile,types};
})();
