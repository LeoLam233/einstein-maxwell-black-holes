import TOD4_TOD5_S1_ACTUAL_TRUE_UNIFORM_FUTURE_COVECTOR_MARGIN_PAYS_STRICT_SPACELIKENESS_OF_THE_ACTUAL_SMOOTH_GRAPH_R3
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_NATIVE_STRICT_CONORMAL_IS_THE_ORIGINAL_MANIFOLD_CROSSING_CLOCK_ON_THE_SAME_ROOM_R2

namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3900000 in
/-- The smooth graph extending through the finite face owes its
defining function to its actual native product read. This is an
ambient assertion even at a boundary event not belonging to the
DOC. The same written unit-cone margin gives positive differential
on the original future null directions and spacelikeness of the
actual graph's tangent kernel. Each chosen side uses its own
given physical product. -/
theorem ClassificationInput.actualS1_the_same_native_smooth_graph_at_its_real_finite_face_pays_a_true_ambient_defining_function_and_null_sign
    (H : ClassificationInput (M:=M) (S:=S)) (p m : M)
    (P : p∈(extChartAt STModel m).source)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel) (h : SpaceModel→ℝ) :
    let e := extChartAt STModel m
    let x := e p
    let q := F.symm x
    let g := chartB (coordTensor H.g m) x
    let W := writtenTime H.timeDirection m x
    x∈F.target→q.1=h q.2→ContDiffAt ℝ ∞ F.symm x→ContDiffAt ℝ ∞ h q.2→
    ∀ c>0,(∀ v : SpaceTimeModel,‖v‖=1→g v v≤0→g v W≤0 →
      let z := fderiv ℝ F.symm x v
      c≤z.1-fderiv ℝ h q.2 z.2) →
    ∃ ρ : M→ℝ,ContMDiffAt STModel RModel ∞ ρ p∧ρ p=0∧
      (∀ᶠ y in 𝓝 p,ρ y=0↔∃ z : SpaceModel,(h z,z)∈F.source∧F (h z,z)=e y)∧
      (∀ v : TVec p,FutureCausal H.g H.timeDirection p v→
        (0:ℝ)<(mfderiv STModel RModel ρ p v : ℝ))∧
      ∀ w : TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w := by
  intro e x q g W xF hq FS hS c c₀ margin
  let b (u : ℝ×SpaceModel) := u.1-h u.2
  let d := b∘F.symm
  let ρ := d∘e
  let D := fderiv ℝ d x
  have bS : ContDiffAt ℝ ∞ b q := contDiffAt_fst.sub (hS.comp q contDiffAt_snd)
  have dS : ContDiffAt ℝ ∞ d x := bS.comp x FS
  have eS : ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ e p :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using P)
  have dM : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) RModel ∞ d x := contMDiffAt_iff_contDiffAt.mpr dS
  have ρS : ContMDiffAt STModel RModel ∞ ρ p := dM.comp p eS
  have zρ : ρ p=0 := sub_eq_zero.mpr hq
  let B := ContinuousLinearMap.fst ℝ ℝ SpaceModel -
    (fderiv ℝ h q.2).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have bD : HasFDerivAt b B q :=
    (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.sub
      ((hS.differentiableAt (by simp)).hasFDerivAt.comp q
        (ContinuousLinearMap.snd ℝ ℝ SpaceModel).hasFDerivAt)
  have Dread (v : SpaceTimeModel) :
      D v=(fderiv ℝ F.symm x v).1-fderiv ℝ h q.2 (fderiv ℝ F.symm x v).2 := by
    have D' : HasFDerivAt d (B.comp (fderiv ℝ F.symm x)) x :=
      bD.comp x ((FS.differentiableAt (by simp)).hasFDerivAt)
    rw [show D=B.comp (fderiv ℝ F.symm x) from D'.fderiv]
    rfl
  have cross (v : SpaceTimeModel) (A : ‖v‖=1) (Bv : g v v≤0) (Cv : g v W≤0) : c≤D v :=
    (Dread v).symm ▸ margin v A Bv Cv
  have dρ (v : TVec p) : (mfderiv STModel RModel ρ p v : ℝ)=D (chartForward m p v) := by
    have Q := congrArg (fun F : TVec p→L[ℝ]ℝ=>F v)
      (mfderiv_comp p (dM.mdifferentiableAt (by simp)) (eS.mdifferentiableAt (by simp)))
    change (mfderiv STModel RModel ρ p v : ℝ)=
      (mfderiv 𝓘(ℝ,SpaceTimeModel) RModel d x (chartForward m p v) : ℝ) at Q
    rwa [mfderiv_eq_fderiv] at Q
  refine ⟨ρ,ρS,zρ,?_,?_,?_⟩
  · have eCont : ContinuousAt e p :=
      (continuousOn_extChartAt m).continuousAt ((isOpen_extChartAt_source m).mem_nhds P)
    filter_upwards [eCont.tendsto.eventually (F.open_target.eventually_mem xF)] with y Y
    let q' := F.symm (e y)
    have qS : q'∈F.source := F.map_target Y
    constructor
    · intro R
      have q0 : q'.1=h q'.2 := sub_eq_zero.mp R
      exact ⟨q'.2,(show (h q'.2,q'.2)=q' from Prod.ext q0.symm rfl).symm ▸ qS,
        (congrArg (fun z=>F z) (show (h q'.2,q'.2)=q' from Prod.ext q0.symm rfl)).trans (F.right_inv Y)⟩
    · rintro ⟨z,Z,E⟩
      change (F.symm (e y)).1-h (F.symm (e y)).2=0
      rw [←E,F.left_inv Z,sub_self]
  · intro v V
    let w := chartForward m p v
    have ww : g w w=H.g p v v := by
      change chartB (coordTensor H.g m) (e p) w w=_
      rw [chartB_read_at_source H.g m p P]
      simp only [w,chartBackward_forward m p P]
    have wW : g w W=H.g p v (H.timeDirection p) := by
      have WV : W=chartForward m p (H.timeDirection p) := by
        change chartForward m (e.symm (e p)) (H.timeDirection (e.symm (e p)))=_
        rw [e.left_inv P]
      rw [WV]
      change chartB (coordTensor H.g m) (e p) w (chartForward m p (H.timeDirection p))=_
      rw [chartB_read_at_source H.g m p P]
      simp only [w,chartBackward_forward m p P]
    have wN : w≠0 := by
      intro E
      have E' := V.2
      rw [←wW,E,map_zero,zero_apply] at E'
      exact (lt_irrefl _ E').elim
    let a := ‖w‖⁻¹
    have a₀ : 0<a := inv_pos.mpr (norm_pos_iff.mpr wN)
    have aN : ‖a•w‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos a₀]
      exact inv_mul_cancel₀ (norm_pos_iff.mpr wN).ne'
    have v0 : g (a•w) (a•w)≤0 := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos a₀.le
        (mul_nonpos_of_nonneg_of_nonpos a₀.le (ww.symm ▸ V.1))
    have vW : g (a•w) W≤0 := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos a₀.le (wW.symm ▸ V.2.le)
    have Hx := cross (a•w) aN v0 vW
    rw [map_smul,smul_eq_mul] at Hx
    rw [dρ]
    exact pos_of_mul_pos_right (c₀.trans_le Hx) a₀.le
  · intro w w0 wD
    let v := chartForward m p w
    have v0 : v≠0 := by
      intro E
      apply w0
      have R := chartBackward_forward m p P w
      rw [show chartForward m p w=0 from E,map_zero] at R
      exact R.symm
    have Dv : D v=0 := (dρ w).symm ▸ wD
    have vsp := actualS1_strict_true_future_conormal_margin_makes_its_kernel_physically_spacelike
      g W D c c₀ cross v v0 Dv
    change 0<chartB (coordTensor H.g m) (e p) v v at vsp
    rw [chartB_read_at_source H.g m p P] at vsp
    simpa only [v,chartBackward_forward m p P] using vsp

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_same_native_smooth_graph_at_its_real_finite_face_pays_a_true_ambient_defining_function_and_null_sign
