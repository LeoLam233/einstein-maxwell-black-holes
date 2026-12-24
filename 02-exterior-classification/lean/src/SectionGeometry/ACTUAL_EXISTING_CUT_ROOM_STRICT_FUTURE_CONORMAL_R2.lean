import TOD4_S1_ACTUAL_EXISTING_ROOM_INVERSE_FROM_NATIVE_JET
import TOD4_S1_ACTUAL_COORIENTATION_FROM_SPACELIKE_KERNEL_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The defining function of the existing native cut room (not a
newly imposed normal) is smooth and strictly future-oriented on
the actual spacelike cut, with the chosen transverse column
allowed to vary from one room to another. -/
theorem actualS1_existing_cut_room_inverse_reads_true_future_conormal
    (e : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (z : SpaceModel) (Z : (0,z)∈e.source) (Es : ContDiffAt ℝ ∞ e (0,z))
    (B : ChartBilinear) (sym : ∀ u w,B u w=B w u)
    (v V : SpaceTimeModel) (VN : B V V<0) (vN : B v v<0) (vF : B v V<0)
    (J : SpaceModel→L[ℝ]SpaceTimeModel)
    (Jpos : ∀ w,w≠0→0<B (J w) (J w))
    (L : (ℝ×SpaceModel)→L[ℝ]SpaceTimeModel) (D : HasFDerivAt e L (0,z))
    (read : ∀ w,L w=w.1 • v+J w.2) :
    let d : SpaceTimeModel→ℝ := Prod.fst∘e.symm
    ContDiffAt ℝ ∞ d (e (0,z)) ∧
    (∀ w,B w w≤0→B w V<0→0<fderiv ℝ d (e (0,z)) w) := by
  intro d
  have ji : Injective J := by
    intro u w P
    by_contra N
    have H := Jpos (u-w) (sub_ne_zero.mpr N)
    rw [map_sub,P,sub_self,map_zero] at H
    exact (lt_irrefl _ H)
  have ex : v∉LinearMap.range J.toLinearMap := by
    rintro ⟨w,Q⟩
    change J w=v at Q
    by_cases H : w=0
    · rw [H,map_zero] at Q
      rw [←Q,map_zero] at vN
      exact (lt_irrefl _ vN)
    · have V := Jpos w H
      rw [Q] at V
      exact V.not_ge vN.le
  have li := actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet J v ji ex L read
  have dim : Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  have ls := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp li
  let A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨li,ls⟩).toContinuousLinearEquiv
  have DS : ContDiffAt ℝ ∞ d (e (0,z)) := contDiffAt_fst.comp _ 
    (actualS1_existing_room_inverse_is_smooth_from_same_forward_jet e (0,z) Z Es A D)
  let ℓ := fderiv ℝ d (e (0,z))
  have C : HasFDerivAt (d∘e) (ℓ.comp L) (0,z) :=
    (DS.differentiableAt (by simp)).hasFDerivAt.comp (0,z) D
  have H : d∘e =ᶠ[𝓝 ((0:ℝ),z)] Prod.fst :=
    (e.open_source.eventually_mem Z).mono (fun w W=>congrArg Prod.fst (e.left_inv W))
  have HH : ℓ.comp L=ContinuousLinearMap.fst ℝ ℝ SpaceModel :=
    C.unique ((ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.congr_of_eventuallyEq H)
  have clk (w : ℝ×SpaceModel) : ℓ (A w)=w.1 :=
    congrArg (fun D : (ℝ×SpaceModel)→L[ℝ]ℝ=>D w) HH
  have lv : ℓ v=1 := by
    have P := clk ((1:ℝ),0)
    change ℓ (L ((1:ℝ),0))=1 at P
    simpa only [read,one_smul,map_zero,add_zero] using P
  have ker (w : SpaceTimeModel) (w0 : w≠0) (W : ℓ w=0) : 0<B w w := by
    obtain ⟨u,U⟩ := (actualS1_same_cut_chart_inverse_conormal_kernel J v A ℓ read clk w).mp W
    change J u=w at U
    have u0 : u≠0 := fun E=>w0 (U.symm.trans (E ▸ J.map_zero))
    exact U ▸ Jpos u u0
  have lvP : 0<ℓ v := lv.symm ▸ zero_lt_one
  have VV : B V v<0 := (sym V v).symm ▸ vF
  have LV := actualS1_same_spacelike_kernel_orients_whole_future_cone B sym ℓ v V vN lvP ker VN.le VV
  exact ⟨DS,fun w W WF=>actualS1_same_spacelike_kernel_orients_whole_future_cone
    B sym ℓ V w VN LV ker W WF⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_existing_cut_room_inverse_reads_true_future_conormal
