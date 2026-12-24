import TOD4_GRAPH_ACTUAL_ODD_REFLECTED_JET_SOURCE
import TOD4_GRAPH_ACTUAL_ODD_FACE_SLAB_R3

/-! The field reflected from the real compact face is Lipschitz in
the same chart, differentiates with the signed slope off the
interface, and consequently has the prescribed full first jet. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphOddExtension (b : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  if 0≤x 0 then b x else -b (actualGraphFaceReflect x)

def actualGraphOddJet (b : SpaceModel→ℝ) (x : SpaceModel) : ActualGraphFullJet :=
  (x,actualGraphOddExtension b x,
    WithLp.toLp 2 (fun i=>fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis i)))

theorem actualGraphFaceReflect_normal (x : SpaceModel) :
    actualGraphFaceReflect x 0= -x 0 := by
  simp [actualGraphFaceReflect_slot,actualGraphFaceSign]

theorem actualGraphFaceReflect_fixes_plane (x : SpaceModel) (h : x 0=0) :
    actualGraphFaceReflect x=x := by
  apply PiLp.ext
  intro i
  rw [actualGraphFaceReflect_slot]
  by_cases hi : i=0
  · subst i
    rw [h,mul_zero]
  · simp [actualGraphFaceSign,hi]

theorem actualGraph_oddExtensionHeight
    (b : SpaceModel→ℝ) (b₀ : ∀ x,x 0=0→b x=0) (x : SpaceModel) :
    actualGraphOddExtension b (actualGraphFaceReflect x)= -actualGraphOddExtension b x := by
  unfold actualGraphOddExtension
  rw [actualGraphFaceReflect_normal]
  rcases lt_trichotomy (x 0) 0 with h|h|h
  · rw [ite_eq_left (by linarith only [h]),ite_eq_right (not_le.mpr h),neg_neg]
  · rw [actualGraphFaceReflect_fixes_plane x h,h,neg_zero,ite_eq_left le_rfl,ite_eq_left le_rfl,b₀ x h,neg_zero]
  · rw [ite_eq_right (by linarith only [h]),ite_eq_left h.le,actualGraphFaceReflect_involutive]

theorem actualGraph_oddExtensionDerivative_negative
    (b : SpaceModel→ℝ) (x : SpaceModel) (hx : x 0<0)
    (D : DifferentiableAt ℝ b (actualGraphFaceReflect x)) :
    ∀ j,fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis j)=
      -actualGraphFaceSign j*fderiv ℝ b (actualGraphFaceReflect x) (endUnitAxis j) := by
  intro j
  let L := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  have res : actualGraphOddExtension b=ᶠ[𝓝 x] fun y=> -b (actualGraphFaceReflect y) := by
    filter_upwards [(isOpen_lt ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 0).continuous) continuous_const).mem_nhds hx] with y hy
    exact ite_eq_right (not_le.mpr hy)
  have h : HasFDerivAt (fun y=> -b (actualGraphFaceReflect y))
      (-((fderiv ℝ b (actualGraphFaceReflect x)).comp L)) x :=
    (D.hasFDerivAt.comp x L.hasFDerivAt).neg
  have dl : L (endUnitAxis j)=actualGraphFaceSign j • endUnitAxis j := actualGraphFaceReflect_axis j
  rw [res.fderiv_eq,h.fderiv,neg_apply,ContinuousLinearMap.comp_apply,dl,
    map_smul,smul_eq_mul,neg_mul]

theorem actualGraph_oddExtensionDerivative_positive
    (b : SpaceModel→ℝ) (x : SpaceModel) (hx : 0<x 0) :
    ∀ j,fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis j)=
      fderiv ℝ b x (endUnitAxis j) := by
  intro j
  have res : actualGraphOddExtension b=ᶠ[𝓝 x] b := by
    filter_upwards [(isOpen_lt continuous_const ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 0).continuous)).mem_nhds hx] with y hy
    exact ite_eq_left hy.le
  rw [res.fderiv_eq]

theorem actualGraph_oddExtensionJetReflect
    (b : SpaceModel→ℝ) (b₀ : ∀ x,x 0=0→b x=0) (x : SpaceModel) (hx : x 0≠0)
    (D : ∀ y,0<y 0→DifferentiableAt ℝ b y) :
    actualGraphOddJet b (actualGraphFaceReflect x)=actualGraphFaceJetReflect (actualGraphOddJet b x) := by
  have hH := actualGraph_oddExtensionHeight b b₀ x
  unfold actualGraphOddJet actualGraphFaceJetReflect
  congr 1
  apply Prod.ext hH
  apply PiLp.ext
  intro i
  change fderiv ℝ (actualGraphOddExtension b) (actualGraphFaceReflect x) (endUnitAxis i)=
    -actualGraphFaceReflect (WithLp.toLp 2
      (fun j=>fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis j))) i
  rw [actualGraphFaceReflect_slot,←neg_mul]
  change _= -actualGraphFaceSign i*fderiv ℝ (actualGraphOddExtension b) x (endUnitAxis i)
  have hsign := actualGraphFaceReflect_normal x
  rcases lt_or_gt_of_ne hx with lo|hi
  · have jr : 0<actualGraphFaceReflect x 0 := by linarith only [hsign,lo]
    rw [actualGraph_oddExtensionDerivative_positive b _ jr,
      actualGraph_oddExtensionDerivative_negative b x lo (D _ jr)]
    calc
      _ = (actualGraphFaceSign i*actualGraphFaceSign i)*
          fderiv ℝ b (actualGraphFaceReflect x) (endUnitAxis i) := by rw [actualGraphFaceReflect_sq,one_mul]
      _ = _ := by ring
  · have jr : actualGraphFaceReflect x 0<0 := by linarith only [hsign,hi]
    have d : DifferentiableAt ℝ b (actualGraphFaceReflect (actualGraphFaceReflect x)) := by
      rw [actualGraphFaceReflect_involutive]
      exact D _ hi
    rw [actualGraph_oddExtensionDerivative_negative b _ jr d,actualGraphFaceReflect_involutive,
      actualGraph_oddExtensionDerivative_positive b _ hi]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceReflect_normal
#print axioms EMClassification.Tod4.actualGraphFaceReflect_fixes_plane
#print axioms EMClassification.Tod4.actualGraph_oddExtensionHeight
#print axioms EMClassification.Tod4.actualGraph_oddExtensionDerivative_negative
#print axioms EMClassification.Tod4.actualGraph_oddExtensionJetReflect
