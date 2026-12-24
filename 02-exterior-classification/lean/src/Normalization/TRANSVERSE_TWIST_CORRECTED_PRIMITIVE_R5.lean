import TOD4_LOCAL_POINCARE_R2
import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2

/-! Replace the disk Stokes step of C30R L581 by an exact
primitive of form−2(P dQ−Q dP) on the same full plane. This
uses the same physical source and gives the same closed-loop
circulation without any separate regularity claim on a disk. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4110
set_option maxHeartbeats 2250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normTwistPotentialCorrection (P Q : E→ℝ) : SectionCovector E :=
  fun y=>(2:ℝ) • (P y • fderiv ℝ Q y-Q y • fderiv ℝ P y)

theorem norm_section_scaled_one_derivative
    (P : E→ℝ) (A : SectionCovector E) (x u v : E)
    (dP : DifferentiableAt ℝ P x) (dA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y=>P y • A y) x u v=
      fderiv ℝ P x u*A x v+P x*fderiv ℝ A x u v := by
  have W := (dP.hasFDerivAt.smul dA.hasFDerivAt).fderiv
  have y := congrArg (fun D:E→L[ℝ] E→L[ℝ]ℝ=>D u v) W
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul] at y
  exact y.trans (by ring)

theorem normTwistPotentialCorrection_actual_exterior
    (P Q : E→ℝ) (x u v : E) (hP : ContDiffAt ℝ 2 P x) (hQ : ContDiffAt ℝ 2 Q x) :
    sectionExteriorAt (normTwistPotentialCorrection P Q) x u v=
      4*(fderiv ℝ P x u*fderiv ℝ Q x v-fderiv ℝ P x v*fderiv ℝ Q x u) := by
  let A := fun y=>P y • fderiv ℝ Q y
  let B := fun y=>Q y • fderiv ℝ P y
  have p₁ := hP.differentiableAt (by decide)
  have q₁ := hQ.differentiableAt (by decide)
  have p₂ := (hP.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have q₂ := (hQ.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dA : DifferentiableAt ℝ A x := p₁.smul q₂
  have dB : DifferentiableAt ℝ B x := q₁.smul p₂
  have eq (u v : E) :
      fderiv ℝ (normTwistPotentialCorrection P Q) x u v=
        2*(fderiv ℝ A x u v-fderiv ℝ B x u v) := by
    have S := congrArg (fun D:E→L[ℝ] E→L[ℝ]ℝ=>D u v)
      (((dA.hasFDerivAt.sub dB.hasFDerivAt).const_smul (2:ℝ)).fderiv)
    simp only [smul_apply,sub_apply,smul_eq_mul] at S
    exact S
  have pq (u v : E) := norm_section_scaled_one_derivative P (fderiv ℝ Q) x u v p₁ q₂
  have qp (u v : E) := norm_section_scaled_one_derivative Q (fderiv ℝ P) x u v q₁ p₂
  have SymP := hP.isSymmSndFDerivAt (by simp) u v
  have SymQ := hQ.isSymmSndFDerivAt (by simp) u v
  change fderiv ℝ (normTwistPotentialCorrection P Q) x u v-
    fderiv ℝ (normTwistPotentialCorrection P Q) x v u=_
  rw [eq u v,eq v u]
  rw [pq u v,qp u v,pq v u,qp v u,SymP,SymQ]
  ring

theorem norm_original_twist_real_closed_has_primitive
    (form : SectionCovector E) (P Q : E→ℝ)
    (hform : Differentiable ℝ form) (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q)
    (source : ∀x u v,sectionExteriorAt form x u v=
      4*(fderiv ℝ P x u*fderiv ℝ Q x v-fderiv ℝ P x v*fderiv ℝ Q x u)) :
    ∃f:E→ℝ,∀x,HasFDerivAt f (form x-normTwistPotentialCorrection P Q x) x := by
  let β := normTwistPotentialCorrection P Q
  let A : SectionCovector E := fun x=>form x-β x
  have hb (x : E) : DifferentiableAt ℝ β x := by
    have dp : ContDiffAt ℝ 2 P x := hP.contDiffAt
    have dq : ContDiffAt ℝ 2 Q x := hQ.contDiffAt
    have p₁ := dp.differentiableAt (by decide)
    have q₁ := dq.differentiableAt (by decide)
    have p₂ := (dp.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
    have q₂ := (dq.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
    exact ((p₁.smul q₂).sub (q₁.smul p₂)).const_smul (2:ℝ)
  have dA : Differentiable ℝ A := fun x=>(hform x).sub (hb x)
  have symm (x u v : E) : fderiv ℝ A x u v=fderiv ℝ A x v u := by
    have cu := congrArg (fun D:E→L[ℝ] E→L[ℝ]ℝ=>D u v) (fderiv_fun_sub (hform x) (hb x))
    have cv := congrArg (fun D:E→L[ℝ] E→L[ℝ]ℝ=>D v u) (fderiv_fun_sub (hform x) (hb x))
    simp only [sub_apply] at cu cv
    change fderiv ℝ A x u v=fderiv ℝ A x v u
    rw [cu,cv]
    have v₁ := source x u v
    have v₂ := normTwistPotentialCorrection_actual_exterior P Q x u v hP.contDiffAt hQ.contDiffAt
    change fderiv ℝ form x u v-fderiv ℝ form x v u=_ at v₁
    change fderiv ℝ β x u v-fderiv ℝ β x v u=_ at v₂
    linarith only [v₁,v₂]
  obtain ⟨f,hf⟩ := (convex_univ : Convex ℝ (Set.univ : Set E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ dA.differentiableOn (fun x _ u v=>symm x u v)
  exact ⟨f,fun x=>hf x (mem_univ x)⟩

end
end EMClassification
#print axioms EMClassification.normTwistPotentialCorrection_actual_exterior
#print axioms EMClassification.norm_original_twist_real_closed_has_primitive

