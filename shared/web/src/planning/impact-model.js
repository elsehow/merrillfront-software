const valid=x=>x && ['equivalent','improvement','tradeoff','uncertain'].includes(x.classification) &&
  x.mean_interval_95?.length===2 && x.worse_probability_interval_95?.length===2 &&
  [x.mean_tolerance,x.path_tolerance,x.worse_probability,...x.mean_interval_95,...x.worse_probability_interval_95].every(Number.isFinite);
const bounds=values=>[Math.min(...values),Math.max(...values)];
// Keep life choices separate. Equivalence must hold in every applicable plan;
// averaging their risks would invent probabilities for the family's decisions.
export function impactSummary(comparisons) {
  if(!comparisons?.length || !comparisons.every(valid)) return {mode:'missing',color:'unknown'};
  const all=test=>comparisons.every(test);
  const mode=all(c=>c.classification==='equivalent') ? 'equivalent' :
    all(c=>['equivalent','improvement'].includes(c.classification)) ? 'improvement' : 'review';
  return {mode,color:mode!=='review' ? 'green' : comparisons.some(c=>c.worse_probability_interval_95[0]>=.25) ? 'red' : 'orange',
    critical:all(c=>c.critical),probability:bounds(comparisons.map(c=>c.worse_probability)),
    upperProbability:Math.max(...comparisons.map(c=>c.worse_probability_interval_95[1])),
    smallMean:all(c=>c.mean_interval_95[0]>=-c.mean_tolerance && c.mean_interval_95[1]<=c.mean_tolerance),
    comparisons};
}
