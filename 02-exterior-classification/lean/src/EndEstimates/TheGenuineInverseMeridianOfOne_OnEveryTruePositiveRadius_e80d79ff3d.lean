import C30RTod6TheOnePuncturedLimitOfActualSpacelikeMeridiansHasItsOwnSmoothRegularHalfGraphAtTheSameAngleOnACommonIntervalBeforeAnySeamReflection
import C30RTod6TheOnePuncturedComparisonLimitInEveryTrueSharpMetricReadsItsOwnRegularGradientAndPressureFromTheTimeAnglesOfTheOriginalRecedingFillings

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap Tod4
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

def c30rTod6TrueRegularSpatialFoot (a:V):P:=(a 0,(a 1,a 2))
theorem c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader:
 ContDiff ℝ ∞ c30rTod6TrueRegularSpatialFoot:=by
 let A:V→E:=fun v=>actualAxisRepack.symm (0,v)
 have sm:ContDiff ℝ ∞ A:=actualAxisRepack.symm.contDiff.comp ((contDiff_const (c:=(0:ℝ))).prodMk contDiff_id)
 have c(i:Ix3):ContDiff ℝ ∞ (fun a:V=>a i):=by
   have eq:(fun v:V=>axisRead i.succ (A v))=(fun v:V=>v i):=
     funext (fun v=>(c30rLead14_actualAxisRepack_symm_reads_all_slots (0,v)).2 i)
   exact eq ▸ (axisRead i.succ).contDiff.comp sm
 exact (c 0).prodMk ((c 1).prodMk (c 2))

/-- Every radial inverse actually obtained from the original punctured
spacelike meridian produces the full nonlinear regraph identity on an open
germ. Its original normalized roof is written, not chosen independently.
These are the spatial map, smoothness and immersion identity in the
geometric zero-trace change of variables. -/
theorem c30rTod6_the_actual_original_positive_inverse_meridian_writes_the_regular_graph_as_the_true_nonlinear_Rindler_immersion_on_each_open_germ_of_the_same_limit
 (t ρ w:P→ℝ)(O:Set Ω)(Oo:IsOpen O)(δ κ ε:ℝ)(kp:0<κ)(ep:0<ε)(y:Ω):
 let U:Set P:=Ioo (0:ℝ) δ×ˢO
 let Up:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
 let Q:=c30rTod6TrueRegularSpatialFoot
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 let R:=fun a:V=>(ρ (Q a)/ε) • endUnitAxis 0+((a 1-y.1)/ε) • endUnitAxis 1+((a 2-y.2)/ε) • endUnitAxis 2
 let h:=fun a:V=>t (J a)/κ
 let j:=actualGraphTiltedRepackImmersion h
 let jr:=actualGraphTiltedRepackImmersion (w ∘ Q)
 let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
 ContDiffOn ℝ ∞ t U → ContDiffOn ℝ ∞ ρ Up→
 (∀p∈Up,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)))→
 ∀x:V,Q x∈Up→0<axisRead 1 (j (R x)) ∧ ContDiffAt ℝ ∞ R x ∧
 ContDiffAt ℝ ∞ j (R x) ∧ jr=ᶠ[𝓝 x] (F∘(j∘R)):=by
 intro U Up Q J R h j jr F ts rs inv
 have qo:ContDiff ℝ ∞ Q:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader
 have Uo:IsOpen U:=isOpen_Ioo.prod Oo
 have Upo:IsOpen Up:=isOpen_Ioo.prod Oo
 have cs0:ContDiff ℝ ∞ (fun a:V=>a 0):=contDiff_fst.comp qo
 have cs1:ContDiff ℝ ∞ (fun a:V=>a 1):=contDiff_fst.comp (contDiff_snd.comp qo)
 have cs2:ContDiff ℝ ∞ (fun a:V=>a 2):=contDiff_snd.comp (contDiff_snd.comp qo)
 have ev:ContDiff ℝ ∞ J:=(contDiff_const.mul cs0).prodMk
   ((contDiff_const.add (contDiff_const.mul cs1)).prodMk (contDiff_const.add (contDiff_const.mul cs2)))
 have x0(a:V):R a 0=ρ (Q a)/ε:=by simp [R,endUnitAxis]
 have x1(a:V):R a 1=(a 1-y.1)/ε:=by simp [R,endUnitAxis]
 have x2(a:V):R a 2=(a 2-y.2)/ε:=by simp [R,endUnitAxis]
 have ax(a:V):J (R a)=(ρ (Q a),(Q a).2):=by
   dsimp only [J,Q,c30rTod6TrueRegularSpatialFoot]
   rw [x0,x1,x2]
   apply Prod.ext
   · field_simp <;> rfl
   · apply Prod.ext <;> field_simp <;> ring
 have time(a:V):κ*h (R a)=t (ρ (Q a),(Q a).2):=by
   change κ*(t (J (R a))/κ)=_
   rw [ax];field_simp
 intro x xp
 have in0:=inv (Q x) xp
 have rS:ContDiffAt ℝ ∞ (fun a=>ρ (Q a)/ε) x:=((rs.contDiffAt (Upo.mem_nhds xp)).comp x qo.contDiffAt).div_const _
 have rJ:ContDiffAt ℝ ∞ R x:=
   ((rS.smul contDiffAt_const).add (((cs1.sub contDiff_const).div_const ε).contDiffAt.smul contDiffAt_const)).add
    (((cs2.sub contDiff_const).div_const ε).contDiffAt.smul contDiffAt_const)
 have p: J (R x)∈U:=by rw [ax];exact in0.1
 have hS:ContDiffAt ℝ ∞ h (R x):=((ts.contDiffAt (Uo.mem_nhds p)).comp _ ev.contDiffAt).div_const _
 have rad:axisRead 1 (j (R x))=R x 0:=(c30rLead14_actualAxisRepack_symm_reads_all_slots (h (R x),R x)).2 0
 refine ⟨by rw [rad,x0];exact div_pos in0.1.1.1 ep,rJ,
   actualAxisRepack.symm.contDiff.contDiffAt.comp _ (hS.prodMk contDiffAt_id),?_⟩
 filter_upwards [qo.continuous.continuousAt.tendsto.eventually (Upo.mem_nhds xp)] with a pa
 obtain ⟨_,cx,sw⟩:=inv (Q a) pa
 let g:=j (R a)
 obtain ⟨t0,T⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (h (R a),R a)
 have g0:axisRead 0 g=h (R a):=t0
 have g1:axisRead 1 g=R a 0:=T 0
 have g2:axisRead 2 g=R a 1:=T 1
 have g3:axisRead 3 g=R a 2:=T 2
 have er:ε*axisRead 1 g=ρ (Q a):=by rw [g1,x0];field_simp
 have a1:y.1+ε*axisRead 2 g=a 1:=by rw [g2,x1];field_simp <;> ring
 have a2:y.2+ε*axisRead 3 g=a 2:=by rw [g3,x2];field_simp <;> ring
 have e0:axisRead 0 (F g)=w (Q a):=by
   change (ε*axisRead 1 g)*Real.sinh (κ*axisRead 0 g)=_
   rw [er,g0,time,sw]
 have e1:axisRead 1 (F g)=a 0:=by
   change (ε*axisRead 1 g)*Real.cosh (κ*axisRead 0 g)=_
   rw [er,g0,time];exact cx
 have e2:axisRead 2 (F g)=a 1:=a1
 have e3:axisRead 3 (F g)=a 2:=a2
 obtain ⟨q0,qt⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (w (Q a),a)
 change jr a=F g
 apply PiLp.ext;intro i;fin_cases i
 · exact q0.trans e0.symm
 · exact (qt 0).trans e1.symm
 · exact (qt 1).trans e2.symm
 · exact (qt 2).trans e3.symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_original_positive_inverse_meridian_writes_the_regular_graph_as_the_true_nonlinear_Rindler_immersion_on_each_open_germ_of_the_same_limit
