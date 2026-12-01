import {expect,it} from 'vitest';
import {impactSummary} from './impact-model.js';
const c=(classification='equivalent',extra={})=>({classification,critical:false,mean_interval_95:[0,.03],mean_tolerance:.1,path_tolerance:.2,worse_probability:0,worse_probability_interval_95:[0,.004],...extra});
it('requires every selected life to support practical equivalence',()=>{
 expect(impactSummary([c(),c()]).mode).toBe('equivalent');
 expect(impactSummary([c(),c('uncertain')]).mode).toBe('review');
 expect(impactSummary([c(),c('tradeoff',{worse_probability:.1})]).probability).toEqual([0,.1]);
 expect(impactSummary([c(),undefined]).mode).toBe('missing');
});
it('retains improvements and does not greenlight poorly known or frequent losses',()=>{
 expect(impactSummary([c(),c('improvement')]).mode).toBe('improvement');
 expect(impactSummary([c('uncertain')]).color).toBe('orange');
 expect(impactSummary([c('tradeoff',{worse_probability_interval_95:[.3,.4]})]).color).toBe('red');
 expect(impactSummary([]).color).toBe('unknown');
});
