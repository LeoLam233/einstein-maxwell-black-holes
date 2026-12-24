import TOD4_S1_ACTUAL_TEMPORAL_OBSERVER_JOINT_SHORT_FLOW
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual fixed-time slice of the joint inverse preserves
the clock. At zero time the spatial derivative is literally the
identity, with the genuine observed velocity as the time column. -/
theorem actualS1_true_vertical_joint_clock_has_local_inverse
    (Φ : E×ℝ→E) (q v : E) (ΦC : ContDiffAt ℝ ∞ Φ (q,0))
    (Z : (fun x=>Φ (x,(0:ℝ)))=ᶠ[𝓝 q] id)
    (D : HasDerivAt (fun t=>Φ (q,t)) v 0) :
    ∃ a : OpenPartialHomeomorph (E×ℝ) (E×ℝ),
      (q,0)∈a.source ∧ (q,0)∈a.target ∧
      (∀ z,a z=(Φ z,z.2)) ∧ (∀ z∈a.target,(a.symm z).2=z.2) ∧
      ContDiffAt ℝ ∞ a.symm (q,0) := by
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let Q := ContinuousLinearMap.snd ℝ E ℝ
  let T : ℝ→L[ℝ]E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let A : (E×ℝ)≃L[ℝ](E×ℝ) :=
    ContinuousLinearEquiv.equivOfInverse ((P+T.comp Q).prod Q) ((P-T.comp Q).prod Q)
      (by intro z; change (z.1+z.2 • v-z.2 • v,z.2)=z; rw [add_sub_cancel_right])
      (by intro z; change (z.1-z.2 • v+z.2 • v,z.2)=z; rw [sub_add_cancel])
  let L := fderiv ℝ Φ (q,0)
  have LD : HasFDerivAt Φ L (q,0) := (ΦC.differentiableAt (by simp)).hasFDerivAt
  let X : E→L[ℝ](E×ℝ) := (ContinuousLinearMap.id ℝ E).prod 0
  have xD : HasFDerivAt (fun x : E=>(x,(0:ℝ))) X q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const (c:=(0:ℝ)) q)
  have left : L.comp X=ContinuousLinearMap.id ℝ E := by
    have Xd := LD.comp q xD
    exact Xd.unique ((hasFDerivAt_id q).congr_of_eventuallyEq Z)
  let Y : ℝ→L[ℝ](E×ℝ) := (0:ℝ→L[ℝ]E).prod (ContinuousLinearMap.id ℝ ℝ)
  have yD : HasFDerivAt (fun t : ℝ=>(q,t)) Y 0 :=
    (hasFDerivAt_const (c:=q) (0:ℝ)).prodMk (hasFDerivAt_id (0:ℝ))
  have right : L.comp Y=T := by
    have Yd := LD.comp 0 yD
    have Dr : HasFDerivAt (fun t=>Φ (q,t)) T 0 := D
    exact Yd.unique Dr
  have H : L=P+T.comp Q := by
    apply ContinuousLinearMap.ext
    intro z
    have e : z=X z.1+Y z.2 := by
      apply Prod.ext
      · change z.1=z.1+0
        rw [add_zero]
      · change z.2=0+z.2
        rw [zero_add]
    have l := congrArg (fun x : E→L[ℝ]E=>x z.1) left
    have r := congrArg (fun x : ℝ→L[ℝ]E=>x z.2) right
    change L (X z.1)=z.1 at l
    change L (Y z.2)=z.2 • v at r
    change L z=z.1+z.2 • v
    calc
      L z=L (X z.1+Y z.2) := congrArg L e
      _=z.1+z.2 • v := by rw [map_add,l,r]
  let J : E×ℝ→E×ℝ := fun z=>(Φ z,z.2)
  have jS : ContDiffAt ℝ ∞ J (q,0) := ΦC.prodMk contDiffAt_snd
  have jD : HasFDerivAt J A.toContinuousLinearMap (q,0) := by
    change HasFDerivAt J ((P+T.comp Q).prod Q) (q,0)
    rw [←H]
    exact LD.prodMk Q.hasFDerivAt
  have Z0 : J (q,0)=(q,0) := by
    apply Prod.ext
    · exact Z.eq_of_nhds
    · rfl
  let a := jS.toOpenPartialHomeomorph J jD (by simp)
  have a0 := jS.mem_toOpenPartialHomeomorph_source jD (by simp)
  refine ⟨a,a0,?_,fun _=>rfl,?_,?_⟩
  · rw [←Z0]
    exact jS.image_mem_toOpenPartialHomeomorph_target jD (by simp)
  · intro z hz
    have result := a.right_inv hz
    change (Φ (a.symm z),(a.symm z).2)=z at result
    have eq := congrArg (fun w : E×ℝ=>w.2) result
    exact eq
  · rw [←Z0]
    exact jS.to_localInverse jD (by simp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_vertical_joint_clock_has_local_inverse
