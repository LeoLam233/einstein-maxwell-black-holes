import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_WHOLE_OPEN_SMOOTH_R2
import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2
import TOD4_S1_ACTUAL_TEMPORAL_EXP_WHOLE_ZERO_SECTION

open Set Filter Function Metric Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- One original auxiliary exponential has a smooth logarithm
on all of one true open pair room at the diagonal, not only
at its central pair. It fixes the zero section over a whole
open base, and every logarithm lies inside the original IVP. -/
theorem actualS1_same_native_auxiliary_Exp_has_smooth_local_Log_on_an_open_pair_room
    {g : Cov2} {O : Set SpaceTimeModel} {p : SpaceTimeModel}
    (A : ActualChartIVP g O p)
    (AS : ∀ v∈A.U,ContDiffAt ℝ ∞ A.sol v)
    (reg : RegularSpray g O) :
    ∃ (E : OpenPartialHomeomorph GeodesicState GeodesicState) (W : Set GeodesicState) (V : Set SpaceTimeModel),
      (∀ t,E t=(t.1,A.exp t)) ∧ IsOpen W ∧ (p,p)∈W∧W⊆E.target∧
      ContDiffOn ℝ ∞ E.symm W ∧
      (∀ w∈W,E.symm w∈E.source∩A.domain ∧ (E.symm w).1=w.1 ∧ A.exp (E.symm w)=w.2) ∧
      IsOpen V∧p∈V∧∀ x∈V,(x,x)∈W∧E.symm (x,x)=(x,0) := by
  obtain ⟨E,Eread,zS,_,_⟩ := actualS1_auxiliary_written_Exp_joint_inverse_is_smooth_at_diagonal A AS
  have F : (E : GeodesicState→GeodesicState)=A.joint := funext Eread
  have DS : ContDiffOn ℝ ∞ E A.domain := by
    rw [F]
    exact fun x X=>(contDiffAt_fst.prodMk (A.actual_exp_contDiffAt_infty AS X)).contDiffWithinAt
  have D := A.joint_deriv_rest
  rw [←F] at D
  obtain ⟨W,Wo,Z,WT,WS⟩ := actualS1_existing_room_inverse_is_smooth_on_one_open_target
    E (p,0) zS A.domain A.domain_open A.domain_mem DS _ D
  have Zp : E (p,0)=(p,p) := by rw [F,A.joint_rest]
  let Y := W∩E.symm ⁻¹' A.domain
  have Yo : IsOpen Y := (E.symm.continuousOn.mono WT).isOpen_inter_preimage Wo A.domain_open
  have Yp : (p,p)∈Y := by
    rw [←Zp]
    exact ⟨Z,by change E.symm (E (p,0))∈A.domain; rw [E.left_inv zS]; exact A.domain_mem⟩
  have YT : Y⊆E.target := inter_subset_left.trans WT
  have read (w : GeodesicState) (W' : w∈Y) :
      E.symm w∈E.source∩A.domain∧(E.symm w).1=w.1∧A.exp (E.symm w)=w.2 := by
    have h := E.right_inv (YT W')
    rw [Eread] at h
    have pair : ((E.symm w).1,A.exp (E.symm w))=(w.1,w.2) := h
    have fst : (E.symm w).1=w.1 := (Prod.mk.inj pair).1
    have snd : A.exp (E.symm w)=w.2 := (Prod.mk.inj pair).2
    exact ⟨⟨E.map_target (YT W'),W'.2⟩,fst,snd⟩
  let V := (fun x : SpaceTimeModel=>(x,x)) ⁻¹' Y ∩
    (fun x : SpaceTimeModel=>(x,(0:SpaceTimeModel))) ⁻¹' (E.source∩A.domain)
  have Vo : IsOpen V := (Yo.preimage (continuous_id.prodMk continuous_id)).inter
    ((E.open_source.inter A.domain_open).preimage (continuous_id.prodMk continuous_const))
  refine ⟨E,Y,V,Eread,Yo,Yp,YT,WS.mono inter_subset_left,read,Vo,⟨Yp,zS,A.domain_mem⟩,?_⟩
  intro x X
  refine ⟨X.1,?_⟩
  have Z : E (x,0)=(x,x) := by rw [Eread,actualS1_auxiliary_exp_fixes_whole_native_zero_section A reg x X.2.2]
  rw [←Z,E.left_inv X.2.1]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_auxiliary_Exp_has_smooth_local_Log_on_an_open_pair_room
