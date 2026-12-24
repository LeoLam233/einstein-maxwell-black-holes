import integration_tod3.PairedFluxActualLocalCutoffStokes

/-! Compact weak switched Stokes in a genuine chart without
artificial box faces. The box is chosen after the true test;
all six geometric boundary fluxes are zero. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

theorem actual_native_switched_compact_test_no_artificial_boundary
    (U : Set SpaceModel) (O : IsOpen U) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) U)
    (sy : ∀ y∈U,∀ i j,h y i j=h y j i)
    (po : ∀ y∈U,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (a b χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (hA : ContDiffOn ℝ ∞ a U) (hB : ContDiffOn ℝ ∞ b U)
    (χs : ContDiff ℝ ∞ χ) (χK : HasCompactSupport χ) (sub : tsupport χ⊆U)
    (hE : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) U)
    (hJ : ∀ i,ContDiffOn ℝ ∞ (fun y=>J y i) U) :
    (∫ x,actualHorizontalChartDensity h x*(χ x*actualNativeSwitchIntrinsicDensity h a b E J x+
      dot (normCutSpatialPartial χ x) (actualNativeSwitchVector a b E J x)))=0 := by
  let L := actualSpaceCubeCL
  let N := fun y : SpaceModel=>max |(L y).1.1| (max |(L y).1.2| |(L y).2|)
  have Nc : Continuous N :=
    (((continuous_fst.comp continuous_fst).comp L.continuous).abs).max
      ((((continuous_snd.comp continuous_fst).comp L.continuous).abs).max
        ((continuous_snd.comp L.continuous).abs))
  obtain ⟨C,CB⟩ := (χK.image Nc).bddAbove
  let R := max C 0+1
  have Rp : 0<R := by
    dsimp [R]
    linarith only [le_max_right C 0]
  have ctrl (y : SpaceModel) (hy : y∈tsupport χ) :
      |(L y).1.1|<R ∧ |(L y).1.2|<R ∧ |(L y).2|<R := by
    have B : N y≤C := CB ⟨y,hy,rfl⟩
    have CR : C<R := (le_max_left C 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have P := B.trans_lt CR
    exact ⟨(le_max_left _ _).trans_lt P,(le_max_of_le_right (le_max_left _ _)).trans_lt P,
      (le_max_of_le_right (le_max_right _ _)).trans_lt P⟩
  have no (x : CubePoint) (cx : |x.1.1|=R ∨ |x.1.2|=R ∨ |x.2|=R) :
      χ (L.symm x)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have K := ctrl (L.symm x) hx
    rw [L.apply_symm_apply] at K
    rcases cx with e|e|e
    · rw [e] at K
      exact (lt_irrefl _ K.1)
    · rw [e] at K
      exact (lt_irrefl _ K.2.1)
    · rw [e] at K
      exact (lt_irrefl _ K.2.2)
  have LR : -R≤R := by linarith only [Rp]
  have rp : |R|=R := abs_of_pos Rp
  have rm : |-R|=R := (abs_neg R).trans rp
  have P := actual_native_cutoff_switch_Stokes_local U O h H sy po a b χ E J hA hB χs χK sub hE hJ
    (-R) R (-R) R (-R) R LR LR LR
    (fun y t=>⟨no ((R,y),t) (Or.inl rp),no ((-R,y),t) (Or.inl rm)⟩)
    (fun x t=>⟨no ((x,R),t) (Or.inr (Or.inl rp)),no ((x,-R),t) (Or.inr (Or.inl rm))⟩)
  let S := actualSpaceCubeEquiv ⁻¹' actualNativeSpinCollarBox (-R) R (-R) R (-R) R
  let g := fun x=>actualHorizontalChartDensity h x*(χ x*actualNativeSwitchIntrinsicDensity h a b E J x+
    dot (normCutSpatialPartial χ x) (actualNativeSwitchVector a b E J x))
  have Pc : (∫ x in S,g x)=0 := by
    dsimp only at P
    have ep (q : ℝ×ℝ) : χ (actualSpaceCubeCL.symm (q,R))=0 := no (q,R) (Or.inr (Or.inr rp))
    have em (q : ℝ×ℝ) : χ (actualSpaceCubeCL.symm (q,-R))=0 := no (q,-R) (Or.inr (Or.inr rm))
    simpa only [ep,em,zero_mul,integral_zero,sub_zero] using P
  have Ssub : tsupport χ⊆S := by
    intro x hx
    obtain ⟨a₀,b₀,c₀⟩ := ctrl x hx
    exact ⟨⟨⟨(abs_lt.mp a₀).1,(abs_lt.mp a₀).2.le⟩,⟨(abs_lt.mp b₀).1,(abs_lt.mp b₀).2.le⟩⟩,
      ⟨(abs_lt.mp c₀).1,(abs_lt.mp c₀).2.le⟩⟩
  have Eoff (x : SpaceModel) (hx : x∉S) : g x=0 := by
    have F : χ=ᶠ[𝓝 x](fun _=>0) := (isClosed_tsupport χ).isOpen_compl.eventually_mem
      (fun p=>hx (Ssub p)) |>.mono (fun _ hy=>image_eq_zero_of_notMem_tsupport hy)
    have D (i : Ix3) : normCutSpatialPartial χ x i=0 := by
      unfold normCutSpatialPartial
      rw [F.fderiv_eq,(hasFDerivAt_const (0:ℝ) x).fderiv]
      rfl
    simp [g,F.self_of_nhds,D,dot]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero
    (ae_of_all _ Eoff)).symm.trans Pc

#print axioms actual_native_switched_compact_test_no_artificial_boundary
end
end EMClassification.Tod3.SwitchedFlux
