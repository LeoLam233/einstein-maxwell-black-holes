import TOD2_CORNER_GNC_ACTUAL_SHEET_RADIAL_JETS_CONSTANT_IN_TIME_R2
import TOD2_CORNER_GNC_ACTUAL_TOP_WORD_PRODUCT_LINEAR

/-! Decompose the very same coefficient into its v=0 function
and a radially flat oscillatory remainder. This is the real
Taylor remainder used at the artificial corner. -/
namespace EMClassification.WedgeEdge
open Set Filter
open EMClassification.Tod3.StationaryRicci
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def gncActualGaussianEraseTime : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  ContinuousLinearMap.id ℝ SpaceTimeModel-(axisRead 0).smulRight (eAxis 0)

theorem gnc_actual_gaussian_erase_time_is_original_shift (x:SpaceTimeModel) :
    gncActualGaussianEraseTime x=x+(-axisRead 0 x) • eAxis 0 := by
  simp [gncActualGaussianEraseTime,sub_eq_add_neg]

theorem gnc_actual_gaussian_erase_time_commutes_same_radial_line (x:SpaceTimeModel) (r:ℝ) :
    gncActualGaussianEraseTime (gncRadialAffine x r)=gncRadialAffine (gncActualGaussianEraseTime x) r := by
  have X : gncActualGaussianEraseTime (eAxis 1)=eAxis 1 := by
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    simp [axisRead,eAxis]
  unfold gncRadialAffine
  rw [map_add,map_smul,X]

theorem gnc_actual_erase_time_preserves_same_radial_words
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (F:ContDiffOn ℝ ∞ f O) (T:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O)
    (x:SpaceTimeModel) (X:x∈O) (n:ℕ) :
    gncActualRealRadialWord n (fun z=>f (gncActualGaussianEraseTime z)) x=
      gncActualRealRadialWord n f (gncActualGaussianEraseTime x) := by
  let K:=gncActualGaussianEraseTime
  have Kx (z:SpaceTimeModel) (Z:z∈O) : K z∈O := by
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    exact T z Z (-axisRead 0 z)
  have F' : ContDiffOn ℝ ∞ (fun z=>f (K z)) O :=
    F.comp K.contDiff.contDiffOn Kx
  have Z0 (z:SpaceTimeModel) : gncRadialAffine z 0=z := by simp [gncRadialAffine]
  have g := gnc_actual_real_radial_word_reads_iteratedDeriv (fun z=>f (K z)) O o F'
    x n 0 ((Z0 x).symm ▸ X)
  have h := gnc_actual_real_radial_word_reads_iteratedDeriv f O o F
    (K x) n 0 ((Z0 (K x)).symm ▸ Kx x X)
  rw [Z0] at g h
  rw [g,h]
  congr 1
  funext r
  exact congrArg f (gnc_actual_gaussian_erase_time_commutes_same_radial_line x r)

theorem gnc_actual_periodic_minus_same_time_zero_is_radially_flat
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (T:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O)
    (Q:∀n:ℕ,gncActualTimeFlatOrder O n f) :
    ∀n:ℕ,gncRealSheetVanishBelow O (fun z=>f z-f (gncActualGaussianEraseTime z)) n := by
  let K:=gncActualGaussianEraseTime
  have F : ContDiffOn ℝ ∞ f O := (Q 0).1
  have Kx (z:SpaceTimeModel) (Z:z∈O) : K z∈O := by
    rw [gnc_actual_gaussian_erase_time_is_original_shift]
    exact T z Z (-axisRead 0 z)
  have F' : ContDiffOn ℝ ∞ (fun z=>f (K z)) O := F.comp K.contDiff.contDiffOn Kx
  intro n z Z R j _
  rw [gnc_actual_real_radial_word_sub f (fun z=>f (K z)) O o F F' j z Z,
    gnc_actual_erase_time_preserves_same_radial_words O o f F T z Z]
  have U := gnc_actual_all_flat_orders_make_every_same_sheet_radial_word_constant
    O o f T Q z Z R (-axisRead 0 z) j
  rw [gnc_actual_gaussian_erase_time_is_original_shift,U,sub_self]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_erase_time_preserves_same_radial_words
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_minus_same_time_zero_is_radially_flat

