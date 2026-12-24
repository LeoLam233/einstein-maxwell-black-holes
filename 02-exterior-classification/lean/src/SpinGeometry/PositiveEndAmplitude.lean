import integration_tod3.SpinActualPhysicalEndHeight
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A global smooth positive amplitude for a growing Dirac seed, constructed
from a positive *germ* on the true distinguished end. No square root at an
ergosurface (or even a continuous extension on the core) is required. The
given exterior expression and all of its germs are retained on a deeper
tail with the original end label; all other labelled ends are untouched. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]

/-- Constant extension on the core and exact far germs for a field defined
smoothly and positively only on one end. No global smooth amplitude input. -/
theorem extend_actual_positive_end_germ (D:ActualSpinEndHeightCover M I) (i:I)
    (B:ℝ) (raw:M→ℝ)
    (regular:∀x∈D.tail i,B<D.depth i x→0<raw x ∧ ContMDiffAt CutModel RModel ∞ raw x) :
    ∃ (L:M→ℝ) (R:ℝ), B<R ∧ 2<R ∧
      ContMDiff CutModel RModel ∞ L ∧ (∀x,0<L x) ∧
      (∀x∈D.tail i,R<D.depth i x→L=ᶠ[𝓝 x] raw) ∧
      (∀x∉D.tail i,L=ᶠ[𝓝 x](fun _=>1)) := by
  classical
  let h := D.localHeight i
  let a := max 2 B + 1
  let R := a+2
  have Ba : B<a := (le_max_right (2:ℝ) B).trans_lt (lt_add_one _)
  have apos : 2<a := (le_max_left (2:ℝ) B).trans_lt (lt_add_one _)
  have hC : ContMDiff CutModel RModel ∞ h := D.localHeight_smooth i
  have read {x:M} (deep : a≤h x) : x∈D.tail i ∧ B<D.depth i x := by
    have tail:x∈D.tail i := by
      by_contra no
      have z:h x=0 := by simp [h,ActualSpinEndHeightCover.localHeight,no]
      rw [z] at deep
      linarith
    have val:h x=actualSpinDepthProfile (D.depth i x) := by simp [h,ActualSpinEndHeightCover.localHeight,tail]
    rw [val] at deep
    exact ⟨tail,Ba.trans_le (deep.trans ((actual_spin_depth_profile_price _ (D.depthNonnegative i x tail)).2))⟩
  let χ := fun x=>Real.smoothTransition (h x-a)
  let L := fun x=>Real.exp (χ x*Real.log (raw x))
  have chC : ContMDiff CutModel RModel ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (hC.sub contMDiff_const)
  have trivial {x:M} (low:h x<a) : L=ᶠ[𝓝 x](fun _=>1) := by
    filter_upwards [hC.continuous.continuousAt (Iio_mem_nhds low)] with y hy
    change Real.exp (Real.smoothTransition (h y-a)*Real.log (raw y))=1
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (show h y<a from hy).le),zero_mul,Real.exp_zero]
  have LC : ContMDiff CutModel RModel ∞ L := by
    intro x
    by_cases small:h x<a
    · exact contMDiffAt_const.congr_of_eventuallyEq (trivial small)
    · obtain ⟨tail,high⟩:=read (le_of_not_gt small)
      obtain ⟨pos,sm⟩:=regular x tail high
      have lg : ContMDiffAt CutModel RModel ∞ (fun z=>Real.log (raw z)) x :=
        (Real.contDiffAt_log.mpr pos.ne').contMDiffAt.comp x sm
      exact Real.contDiff_exp.contMDiff.contMDiffAt.comp x ((chC x).mul lg)
  refine ⟨L,R,by dsimp [R];linarith,by dsimp [R];linarith,LC,fun _=>Real.exp_pos _,?_,?_⟩
  · intro x tail high
    have de:ContinuousAt (D.depth i) x := (D.depthSmooth i).continuousOn.continuousAt ((D.tailOpen i).mem_nhds tail)
    filter_upwards [(D.tailOpen i).mem_nhds tail,de (Ioi_mem_nhds high)] with y yt yr
    have late : R<D.depth i y:=yr
    have cut : 2≤D.depth i y := by dsimp [R] at late;linarith
    have ex : h y=D.depth i y := by
      simp [h,ActualSpinEndHeightCover.localHeight,yt,actual_spin_depth_profile_far _ cut]
    have one : 1≤h y-a := by rw [ex]; dsimp [R] at late;linarith
    have p : 0<raw y := (regular y yt (by dsimp [R] at late;linarith)).1
    change Real.exp (Real.smoothTransition (h y-a)*Real.log (raw y))=raw y
    rw [Real.smoothTransition.one_of_one_le one,one_mul,Real.exp_log p]
  · intro x no
    apply trivial
    have z:h x=0 := by simp [h,ActualSpinEndHeightCover.localHeight,no]
    rw [z]
    linarith

#print axioms extend_actual_positive_end_germ
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin