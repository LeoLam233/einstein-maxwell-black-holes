import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2
import TOD4_S1_ACTUAL_SMOOTH_CUT_CORNER_MAX_EDGE_AND_FINITE_COMPONENTS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem actualS1_native_zero_sheet_implicit
    (d : Y×ℝ→ℝ) (y : Y) (D : ContDiffAt ℝ ∞ d (y,0))
    (Z : d (y,0)=0) (N : fderiv ℝ d (y,0) (0,1)≠0) :
    ∃ a : Y→ℝ,ContDiffAt ℝ ∞ a y ∧ a y=0 ∧ ∀ᶠ w in 𝓝 y,d (w,a w)=0 := by
  let L : ℝ→L[ℝ]ℝ := (fderiv ℝ d (y,0)).comp (ContinuousLinearMap.inr ℝ Y ℝ)
  let c := fderiv ℝ d (y,0) (0,1)
  have c0 : c≠0 := N
  have E : L=c • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro s
    change fderiv ℝ d (y,0) (0,s)=c*s
    rw [show ((0,s):Y×ℝ)=s • ((0,1):Y×ℝ) by simp,map_smul,smul_eq_mul]
    exact mul_comm _ _
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let I : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℝ ℝ) J
    (fun z=>by change c⁻¹*(c*z)=z; field_simp) (fun z=>by change c*(c⁻¹*z)=z; field_simp)
  have good : L.IsInvertible := by rw [E]; exact ⟨I,rfl⟩
  let a := D.implicitFunction (by decide) good
  have S : ContDiffAt ℝ ∞ a y := D.contDiffAt_implicitFunction _ _
  have P : ∀ᶠ q : Y×ℝ in 𝓝 (y,0), d q=d (y,0)↔a q.1=q.2 :=
    D.eventually_apply_eq_iff_implicitFunction _ _
  have ay : a y=0 := (P.self_of_nhds).mp rfl
  have T : Tendsto (fun w=>(w,a w)) (𝓝 y) (𝓝 (y,0)) := by
    rw [←ay]
    exact (continuousAt_id.prodMk S.continuousAt).tendsto
  exact ⟨a,S,ay,(T.eventually P).mono (fun w W=>(W.mpr rfl).trans Z)⟩

/-- The same smooth new cut through a completed ordinary corner
produces both actual zero sheets. Nonnegative signed coordinates
then start at the maximum of the two smooth roots, not at a
newly chosen edge or a model cylinder. -/
theorem actualS1_new_smooth_corner_graph_produces_same_two_zero_sheets
    (f : Y×ℝ→ℝ) (y : Y) (D : ContDiffAt ℝ ∞ f (y,0))
    (Z : f (y,0)=0) (slope : |fderiv ℝ f (y,0) (0,1)|<1) :
    ∃ a b : Y→ℝ, ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ b y ∧ a y=0 ∧ b y=0 ∧
      ∀ᶠ w in 𝓝 y, a w+f (w,a w)=0 ∧ b w-f (w,b w)=0 := by
  let A := fun z : Y×ℝ=>z.2+f z
  let B := fun z : Y×ℝ=>z.2-f z
  have AD : ContDiffAt ℝ ∞ A (y,0) := contDiff_snd.contDiffAt.add D
  have BD : ContDiffAt ℝ ∞ B (y,0) := contDiff_snd.contDiffAt.sub D
  have AZ : A (y,0)=0 := by simp [A,Z]
  have BZ : B (y,0)=0 := by simp [B,Z]
  let L : (Y×ℝ)→L[ℝ]ℝ := ContinuousLinearMap.snd ℝ Y ℝ
  have l : HasFDerivAt (fun z : Y×ℝ=>z.2) L (y,0) := L.hasFDerivAt
  have J := (D.differentiableAt (by simp)).hasFDerivAt
  have rA : fderiv ℝ A (y,0) (0,1)=1+fderiv ℝ f (y,0) (0,1) := by
    have HA : HasFDerivAt A _ (y,0) := l.add J
    rw [HA.fderiv]
    rfl
  have rB : fderiv ℝ B (y,0) (0,1)=1-fderiv ℝ f (y,0) (0,1) := by
    have HB : HasFDerivAt B _ (y,0) := l.sub J
    rw [HB.fderiv]
    rfl
  have NA : fderiv ℝ A (y,0) (0,1)≠0 := by
    rw [rA]; exact (show 0<1+fderiv ℝ f (y,0) (0,1) by linarith only [(abs_lt.mp slope).1]).ne'
  have NB : fderiv ℝ B (y,0) (0,1)≠0 := by
    rw [rB]; exact (show 0<1-fderiv ℝ f (y,0) (0,1) by linarith only [(abs_lt.mp slope).2]).ne'
  obtain ⟨a,aS,a0,aE⟩ := actualS1_native_zero_sheet_implicit A y AD AZ NA
  obtain ⟨b,bS,b0,bE⟩ := actualS1_native_zero_sheet_implicit B y BD BZ NB
  exact ⟨a,b,aS,bS,a0,b0,aE.and bE⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_new_smooth_corner_graph_produces_same_two_zero_sheets