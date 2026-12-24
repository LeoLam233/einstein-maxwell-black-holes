import integration_tod3.SpinActualPhysicalSignedLocalLift
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The actual orthogonal transition matrices of the local oriented frames
give one projection in a fixed finite Cartesian space. The labels are the
same labels to which the partition is subordinate. Every input matrix is
only required on its genuine overlap; the shadow values off that overlap
are multiplied by zero and need never be extended. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function Filter
open scoped BigOperators Topology Matrix
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X] [Fintype I]

/-- Square-root partition coordinates give the physical block embedding
from one named local coframe into the finite direct sum of all of them. -/
def physicalFrameBlockEmbed (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix) (k : I) (x : X) :
    Matrix (I×Fin 3) (Fin 3) ℝ :=
  fun i j=>w i.1 x * r i.1 k x i.2 j

/-- Orthogonal projection computed from the same old physical rotations. -/
def physicalFrameBlockProjector (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix) (x : X) :
    Matrix (I×Fin 3) (I×Fin 3) ℝ :=
  fun i j=>w i.1 x * w j.1 x * r i.1 j.1 x i.2 j.2

omit [TopologicalSpace X] in
lemma physical_frame_block_embed_is_isometric_on_the_actual_named_coordinates
    (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix) (x : X) (k : I) (hk : w k x≠0)
    (sum : ∑ i,w i x^2=1)
    (rot : ∀ i j,w i x≠0→w j x≠0→(r i j x).transpose*r i j x=1) :
    (physicalFrameBlockEmbed w r k x).transpose*physicalFrameBlockEmbed w r k x=1 := by
  classical
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ i : I, ∑ j : Fin 3,(w i x * r i k x j a)*(w i x * r i k x j b))=
    (1:SpinRealMatrix) a b
  have e (i : I) : (∑ j : Fin 3,(w i x * r i k x j a)*(w i x * r i k x j b))=
      w i x^2 * (1:SpinRealMatrix) a b := by
    by_cases hi : w i x=0
    · simp [hi]
    · have E := congrArg (fun R : SpinRealMatrix=>R a b) (rot i k hi hk)
      change ((r i k x).transpose * r i k x) a b=(1:SpinRealMatrix) a b at E
      rw [Matrix.mul_apply] at E
      simp only [Matrix.transpose_apply] at E
      rw [←E,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
  simp only [e,←Finset.sum_mul,sum,one_mul]

omit [TopologicalSpace X] [Fintype I] in
lemma physical_frame_block_projection_factorizes_using_the_same_chosen_actual_local_frame
    (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix) (x : X) (k : I) (hk : w k x≠0)
    (rev : ∀ i j,w i x≠0→w j x≠0→(r i j x).transpose=r j i x)
    (coc : ∀ i j l,w i x≠0→w j x≠0→w l x≠0 → (r i j x) * (r j l x) = r i l x) :
    physicalFrameBlockEmbed w r k x*(physicalFrameBlockEmbed w r k x).transpose=
      physicalFrameBlockProjector w r x := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  change (∑ j : Fin 3,(w a.1 x*r a.1 k x a.2 j)*(w b.1 x*r b.1 k x b.2 j))=
    w a.1 x*w b.1 x*r a.1 b.1 x a.2 b.2
  by_cases F : w a.1 x=0
  · simp [F]
  by_cases G : w b.1 x=0
  · simp [G]
  have E : r a.1 k x * (r b.1 k x).transpose=r a.1 b.1 x := by
    rw [rev b.1 k G hk,coc a.1 k b.1 F hk G]
  have Q := congrArg (fun M : SpinRealMatrix=>M a.2 b.2) E
  change (r a.1 k x*(r b.1 k x).transpose) a.2 b.2=r a.1 b.1 x a.2 b.2 at Q
  rw [Matrix.mul_apply] at Q
  simp only [Matrix.transpose_apply] at Q
  rw [←Q,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [TopologicalSpace X] in
theorem physical_frame_block_projection_is_idempotent_on_the_same_actual_frame_ranges
    (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix) (x : X)
    (sum : ∑ i,w i x^2=1)
    (rot : ∀ i j,w i x≠0→w j x≠0→(r i j x).transpose*r i j x=1)
    (rev : ∀ i j,w i x≠0→w j x≠0→(r i j x).transpose=r j i x)
    (coc : ∀ i j l,w i x≠0→w j x≠0→w l x≠0 → (r i j x) * (r j l x) = r i l x) :
    physicalFrameBlockProjector w r x*physicalFrameBlockProjector w r x=physicalFrameBlockProjector w r x := by
  classical
  obtain ⟨k,hk⟩ : ∃ k,w k x≠0 := by
    by_contra h
    have zero (i : I) : w i x=0 := not_ne_iff.mp (fun e=>h ⟨i,e⟩)
    simp [zero] at sum
  let L := physicalFrameBlockEmbed w r k x
  have unit : L.transpose*L=1 :=
    physical_frame_block_embed_is_isometric_on_the_actual_named_coordinates w r x k hk sum rot
  have prod : L*L.transpose=physicalFrameBlockProjector w r x :=
    physical_frame_block_projection_factorizes_using_the_same_chosen_actual_local_frame w r x k hk rev coc
  rw [←prod]
  calc
    (L*L.transpose)*(L*L.transpose)=L*(L.transpose*L)*L.transpose := by
      simp only [Matrix.mul_assoc]
    _=L*L.transpose := by rw [unit,Matrix.mul_one]

private theorem physical_rotation_entry_bounded (R : SpinRealMatrix)
    (ortho : R.transpose*R=1) (i j : Fin 3) : |R i j|≤1 := by
  have hs : ∑ k : Fin 3,(R k j)^2=1 := by
    have e := congrArg (fun B : SpinRealMatrix=>B j j) ortho
    change (R.transpose*R) j j=(1:SpinRealMatrix) j j at e
    rw [Matrix.mul_apply,Matrix.one_apply_eq] at e
    simpa only [Matrix.transpose_apply,pow_two] using e
  have le : (R i j)^2≤1 := hs ▸ Finset.single_le_sum
    (f:=fun k : Fin 3=>(R k j)^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  have rel : |R i j|^2≤1 := by simpa only [sq_abs] using le
  nlinarith only [rel,abs_nonneg (R i j),sq_nonneg (|R i j|-1)]

omit [Fintype I] in
theorem physical_frame_block_projection_is_continuous_without_any_extension_of_the_old_rotations
    (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix)
    (cw : ∀ i,Continuous (w i))
    (cr : ∀i j,ContinuousOn (r i j) {x | w i x≠0 ∧ w j x≠0})
    (rot : ∀ x i j,w i x≠0→w j x≠0→(r i j x).transpose*r i j x=1) :
    Continuous (physicalFrameBlockProjector w r) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_iff_continuousAt.mpr
  intro x
  let u := fun y=>w a.1 y*w b.1 y
  let v := fun y=>r a.1 b.1 y a.2 b.2
  have uc : Continuous u := (cw a.1).mul (cw b.1)
  let W := {y | w a.1 y≠0 ∧ w b.1 y≠0}
  have Wo : IsOpen W := (isOpen_ne_fun (cw a.1) continuous_const).inter
    (isOpen_ne_fun (cw b.1) continuous_const)
  have prod_bound (z : X) : |u z*v z|≤|u z| := by
    by_cases h : z∈W
    · have ev := physical_rotation_entry_bounded (r a.1 b.1 z) (rot z a.1 b.1 h.1 h.2) a.2 b.2
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ev (abs_nonneg _)).trans_eq (mul_one _)
    · have uz : u z=0 := by
        by_contra hn
        exact h ⟨fun e=>hn (by simp [u,e]),fun e=>hn (by simp [u,e])⟩
      simp only [uz,zero_mul,abs_zero,le_refl]
  change ContinuousAt (fun y=>u y*v y) x
  by_cases hx : x∈W
  · have rx := ((cr a.1 b.1 x hx).continuousAt (Wo.mem_nhds hx))
    have evc : Continuous (fun B : SpinRealMatrix=>B a.2 b.2) :=
      (continuous_apply b.2).comp (continuous_apply a.2)
    exact uc.continuousAt.mul (evc.continuousAt.comp rx)
  · have uz : u x=0 := by
      by_contra hn
      exact hx ⟨fun e=>hn (by simp [u,e]),fun e=>hn (by simp [u,e])⟩
    change Tendsto (fun y=>u y*v y) (𝓝 x) (𝓝 (u x*v x))
    rw [uz,zero_mul]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have cut : abs (u x)<ε := by simpa only [uz,abs_zero]
    have ev : ∀ᶠ y in 𝓝 x,abs (u y)<ε :=
      uc.continuousAt.abs.eventually (isOpen_Iio.mem_nhds cut)
    filter_upwards [ev] with y h
    simpa only [Real.dist_eq,sub_zero] using (prod_bound y).trans_lt h

variable [DecidableEq I]

private def finiteMatrixToOperator {d : Type*} [Fintype d] [DecidableEq d] :
    Matrix d d ℝ→ₗ[ℝ](d→ℝ)→L[ℝ](d→ℝ) where
  toFun M := M.mulVecLin.toContinuousLinearMap
  map_add' M N := by
    ext x i
    change ((M+N).mulVec x) i=(M.mulVec x) i+(N.mulVec x) i
    rw [Matrix.add_mulVec]
    rfl
  map_smul' t M := by
    ext x i
    change ((t • M).mulVec x) i=t*(M.mulVec x) i
    rw [Matrix.smul_mulVec]
    rfl

/-- The compact-parameter frame transport consumes this very projection
as a continuous bounded operator on one finite Cartesian space. -/
theorem actual_physical_overlap_cocycle_builds_its_continuous_idempotent_operator_without_any_global_frame
    (w : I→X→ℝ) (r : I→I→X→SpinRealMatrix)
    (cw : ∀ i,Continuous (w i))
    (cr : ∀i j,ContinuousOn (r i j) {x | w i x≠0 ∧ w j x≠0})
    (sum : ∀ x,∑ i,w i x^2=1)
    (rot : ∀ x i j,w i x≠0→w j x≠0→(r i j x).transpose*r i j x=1)
    (rev : ∀ x i j,w i x≠0→w j x≠0→(r i j x).transpose=r j i x)
    (coc : ∀ x i j l,w i x≠0→w j x≠0→w l x≠0 → (r i j x) * (r j l x) = r i l x) :
    ∃ P : C(X,(I×Fin 3→ℝ)→L[ℝ](I×Fin 3→ℝ)),
      (∀ x v,P x v=(physicalFrameBlockProjector w r x).mulVec v) ∧
      ∀ x v,P x (P x v)=P x v := by
  let Pm := physicalFrameBlockProjector w r
  let Packer : ((I×Fin 3)×(I×Fin 3)→ℝ)→ₗ[ℝ] Matrix (I×Fin 3) (I×Fin 3) ℝ := {
    toFun := fun a i j=>a (i,j)
    map_add' _ _ := rfl
    map_smul' := by
      intro t a
      ext i j
      change t*a (i,j)=t*a (i,j)
      rfl }
  let L : ((I×Fin 3)×(I×Fin 3)→ℝ)→ₗ[ℝ](I×Fin 3→ℝ)→L[ℝ](I×Fin 3→ℝ) :=
    finiteMatrixToOperator.comp Packer
  have Lc : Continuous L := L.toContinuousLinearMap.continuous
  have pC := physical_frame_block_projection_is_continuous_without_any_extension_of_the_old_rotations w r cw cr rot
  let encoded : X→(I×Fin 3)×(I×Fin 3)→ℝ := fun x i=>Pm x i.1 i.2
  have encC : Continuous encoded := continuous_pi (fun i=>
    (continuous_apply i.2).comp ((continuous_apply i.1).comp pC))
  let P : C(X,(I×Fin 3→ℝ)→L[ℝ](I×Fin 3→ℝ)) := ⟨L ∘ encoded,Lc.comp encC⟩
  refine ⟨P,fun _ _=>rfl,?_⟩
  intro x v
  change (Pm x).mulVec ((Pm x).mulVec v)=(Pm x).mulVec v
  rw [Matrix.mulVec_mulVec,physical_frame_block_projection_is_idempotent_on_the_same_actual_frame_ranges
    w r x (sum x) (rot x) (rev x) (coc x)]

#print axioms physical_frame_block_embed_is_isometric_on_the_actual_named_coordinates
#print axioms actual_physical_overlap_cocycle_builds_its_continuous_idempotent_operator_without_any_global_frame
end
end EMClassification.Tod3.SpinClifford
