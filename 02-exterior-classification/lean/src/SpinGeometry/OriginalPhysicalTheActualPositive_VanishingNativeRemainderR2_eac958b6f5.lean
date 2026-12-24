import C30RSeatSpin.OriginalPhysicalTheSameAllDegenerateDoubleAndItsActualUnmodifiedDiracEndDataGiveZeroDefectWithoutAFiniteFaceBookR2
import integration_tod3.SpinActualTheTrueWrittenMaxwellVectorErrorAgainstTheOriginalHeightGradientPaysTheEntireUnscaledRimAndItsDerivativeBound

/-! The actual signed Dirac exhaustion uses the original switched-current
pairings. In the true positive ADM room their difference is the native
Maxwell vector error tested against the very same logarithmic gradient.
Neither a second field on the other half nor an independent flux limit
is used. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford RestHarmonic SpinRegularization
open SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

variable {X I : Type*} [TopologicalSpace X]

set_option maxHeartbeats 11000000 in
theorem the_original_switched_positive_rim_and_the_same_native_Maxwell_remainder_are_exactly_the_same_contraction
    (A : ActualSpatialMetricAtlas X) (U : Set X) (Uo : IsOpen U) [Nonempty U]
    (sm : ∀q r,ContDiffOn ℝ ∞ (A.transition q r) (A.spinOverlap q r))
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (u Λ : X→ℝ) (us : restActualSpatialWrittenSmooth A u)
    (p x : U) (xs : x.val∈(A.chart p.val).source)
    (sy : ∀j k,A.metric p.val (A.chart p.val x.val) j k=A.metric p.val (A.chart p.val x.val) k j)
    (pos : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p.val (A.chart p.val x.val)) v) :
    let c := A.chart p.val
    let d := actualNativeFrameD (A.metric p.val) (u ∘ c.symm) (c x.val)
    let a := actualNativeFrameD (A.metric p.val) (Λ ∘ c.symm) (c x.val)
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0)
    Λ x.val*(actualDoubleSwitchedPairing (A:=A) E₀ u x.val-
      actualDoubleSwitchedPairing (A:=A) Z₀ u x.val/2)-dot d a =
        dot3 d (Λ x.val • actualOriginalNativeTransportEPlusOnTheChosenHalf A
          (Homeomorph.refl X) U Uo E Z p.val (c x.val)-a) := by
  classical
  intro c d a E₀ Z₀
  let B := A.restrictOpen U Uo
  let y := c x.val
  let k := B.chart p
  let φ := u ∘ (Subtype.val : U→X)
  let l := Λ ∘ (Subtype.val : U→X)
  have sx : x∈k.source := by
    change x∈(A.restrictOpenChart U Uo p).source
    rw [A.restrictOpenChart_source U Uo p]
    exact xs
  have ky : k x=y := A.restrictOpenChart_apply U Uo p x
  have yt : y∈k.target := ky ▸ k.map_source sx
  have Yt : y∈c.target := c.map_source xs
  have ik (g : X→ℝ) :
      ((g ∘ (Subtype.val : U→X)) ∘ k.symm)=ᶠ[𝓝 y](g ∘ c.symm) := by
    filter_upwards [k.open_target.mem_nhds yt] with z hz
    exact congrArg g (A.restrictOpenChart_inv_apply U Uo p z hz)
  have fs : restActualSpatialWrittenSmooth B φ := by
    intro q
    have sub : (B.chart q).target⊆(A.chart q.val).target := by
      change (A.restrictOpenChart U Uo q).target⊆_
      rw [A.restrictOpenChart_target U Uo q]
      exact inter_subset_left
    exact ((us q.val).mono sub).congr
      (fun z hz=>congrArg u (A.restrictOpenChart_inv_apply U Uo q z hz))
  have K (g : X→ℝ) :
      actualNativeFrameD (B.metric p) ((g ∘ (Subtype.val : U→X)) ∘ k.symm) (k x) =
        actualNativeFrameD (A.metric p.val) (g ∘ c.symm) y := by
    rw [ky]
    unfold actualNativeFrameD normCutSpatialPartial
    rw [(ik g).fderiv_eq]
    rfl
  have eu : (Homeomorph.refl X) (c.symm y)∈U := by
    change c.symm (c x.val)∈U
    rw [c.left_inv xs]
    exact x.property
  have es : (Homeomorph.refl X) (c.symm y)∈c.source := c.map_target Yt
  let px : U := ⟨(Homeomorph.refl X) (c.symm y),eu⟩
  have xx : px=x := Subtype.ext (c.left_inv xs)
  have R : (c ∘ Homeomorph.refl X ∘ c.symm)=ᶠ[𝓝 y](id : SpaceModel→SpaceModel) := by
    filter_upwards [c.open_target.mem_nhds Yt] with z hz
    exact c.right_inv hz
  have dj : fderiv ℝ (c ∘ Homeomorph.refl X ∘ c.symm) y=ContinuousLinearMap.id ℝ SpaceModel :=
    R.fderiv_eq.trans (fderiv_id (𝕜:=ℝ) (x:=y))
  have vector := actual_native_EPlus_in_the_chosen_half_uses_the_forward_image_of_the_single_original_vector
    A (Homeomorph.refl X) (actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A sm)
    (fun _=>rfl) U Uo E Z p.val p y Yt eu es
  change _=(actualSpinCoframe (A.metric p.val y)).mulVec
    (fderiv ℝ (c ∘ Homeomorph.refl X ∘ c.symm) (c (c.symm y))
      (actualPhysicalTransportEPlusVector E Z p (k px))).ofLp at vector
  rw [c.right_inv Yt,dj,ContinuousLinearMap.id_apply,xx] at vector
  have V : actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E Z p.val y =
      actualPhysicalTransportNativeEPlus E Z p (k x) := by
    rw [vector,ky]
    rfl
  have sg : ∀j k,(B.metric p) ((B.chart p) x) j k=(B.metric p) ((B.chart p) x) k j := by
    change ∀j l,(A.metric p.val) (k x) j l=(A.metric p.val) (k x) l j
    rw [ky]
    exact sy
  have pg : ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p (B.chart p x)) v := by
    change ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p.val (k x)) v
    rw [ky]
    exact pos
  have q := actual_spin_the_intrinsic_original_flux_pairing_is_exactly_the_native_unscaled_vector_error_tested_against_its_own_height
    E Z φ l fs p x sx sg pg
  change Λ x.val*(E.pairing φ x-Z.pairing φ x/2)-
    dot (actualNativeFrameD (B.metric p) (φ ∘ k.symm) (k x)) (actualNativeFrameD (B.metric p) (l ∘ k.symm) (k x)) =
      dot3 (actualNativeFrameD (B.metric p) (φ ∘ k.symm) (k x))
        (Λ x.val • actualPhysicalTransportNativeEPlus E Z p (k x)-actualNativeFrameD (B.metric p) (l ∘ k.symm) (k x)) at q
  rw [K u,K Λ,←V] at q
  rw [actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo u E (fun _=>0) x,
    actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo u Z (fun _=>0) x]
  exact q

variable [ChartedSpace SpaceModel X] [Fintype I]

set_option maxHeartbeats 13000000 in
theorem the_same_measured_ADM_rim_and_its_actual_vanishing_native_vector_supply_both_true_growing_Dirac_flux_hypotheses
    (A : ActualSpatialMetricAtlas X) (F : ActualC30RMarkedSpinLift A)
    (U : Set X) (Uo : IsOpen U) [Nonempty U]
    (sm : ∀q r,ContDiffOn ℝ ∞ (A.transition q r) (A.spinOverlap q r))
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (D : ActualSpinEndHeightCover X I) (i : I) (p : U)
    (ts : D.tail i⊆(A.chart p.val).source) (tu : D.tail i⊆U)
    (uSmooth : restActualSpatialWrittenSmooth A D.height)
    (σ : ℝ) (hand : σ=1 ∨ σ= -1)
    (sy : ∀y∈(A.chart p.val).target,∀j k,A.metric p.val y j k=A.metric p.val y k j)
    (pos : ∀y∈(A.chart p.val).target,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p.val y) v)
    (marked : ∀y∈(A.chart p.val).target,
      F.coframe p.val y=actualPhysicalOrientedSpinCoframe σ (A.metric p.val y))
    (grad : ∃T B : ℝ,∀x∈U∩D.tail i,T≤D.height x→F.physicalScalarGradientLength D.height x≤B)
    (bounds : ∃C : ℝ,0≤C ∧ ∀ᶠ x in D.markedEndFilter i,∀ hx:x∈U,
      |E.pairing (D.height ∘ Subtype.val) ⟨x,hx⟩|≤C ∧
      |Z.pairing (D.height ∘ Subtype.val) ⟨x,hx⟩|≤C)
    (Λ : X→ℝ) (large : ∀ᶠ x in D.markedEndFilter i,1≤Λ x) :
    let c := A.chart p.val
    let d := fun x=>actualNativeFrameD (A.metric p.val) (D.height ∘ c.symm) (c x)
    let v := fun x=>actualNativeFrameD (A.metric p.val) (Λ ∘ c.symm) (c x)
    let a := fun x=>dot (d x) (v x)
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0)
    Tendsto (fun x=>Λ x • actualOriginalNativeTransportEPlusOnTheChosenHalf A
      (Homeomorph.refl X) U Uo E Z p.val (c x)-v x) (D.markedEndFilter i) (𝓝 0) →
    ∃ H B : ℝ,0≤B ∧
      (∀ᶠ x in D.markedEndFilter i,|a x/Λ x|≤H ∧ dot (d x) (d x)≤B^2) ∧
      Tendsto (fun x=>Λ x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x-
        actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) := by
  classical
  intro c d v a E₀ Z₀ vec
  let vdiff := fun x=>Λ x • actualOriginalNativeTransportEPlusOnTheChosenHalf A
    (Homeomorph.refl X) U Uo E Z p.val (c x)-v x
  let pe := fun x=>actualDoubleSwitchedPairing (A:=A) E₀ D.height x
  let pz := fun x=>actualDoubleSwitchedPairing (A:=A) Z₀ D.height x
  have onE : ∀ᶠ x in D.markedEndFilter i,x∈D.tail i :=
    (D.eventually_on_same_marked_end i _).2 ⟨0,fun _ h _=>h⟩
  have heightFar : Tendsto D.height (D.markedEndFilter i) atTop := by
    apply tendsto_atTop.mpr
    intro T
    apply (D.eventually_on_same_marked_end i _).2
    refine ⟨max 2 T,fun x hx d=>?_⟩
    have d₂ : 2≤D.depth i x := (le_max_left _ _).trans d
    rw [D.height_on_end i hx,actual_spin_depth_profile_far _ d₂]
    exact (le_max_right _ _).trans d
  obtain ⟨T,B₀,gr⟩ := grad
  let B := max 0 B₀
  have Bp : 0≤B := le_max_left _ _
  have dd : ∀ᶠ x in D.markedEndFilter i,sq3 (d x)≤B^2 := by
    filter_upwards [onE,heightFar.eventually_ge_atTop T] with x hx ht
    have xs : x∈c.source := ts hx
    have yT : c x∈c.target := c.map_source xs
    have mark : F.coframe p.val=ᶠ[𝓝 (c x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p.val y)) :=
      (c.open_target.eventually_mem yT).mono (fun y hy=>marked y hy)
    have g := actual_marked_written_gradient_square_on_same_chart F D.height uSmooth p.val x xs σ hand sy pos mark
    change _=sq3 (d x) at g
    have len : Real.sqrt (sq3 (d x))≤B := by
      rw [←g]
      exact (gr x ⟨tu hx,hx⟩ ht).trans (le_max_right _ _)
    rw [←Real.sq_sqrt (norm_sq3_nonneg (d x))]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) Bp).mpr len
  have read : ∀ᶠ x in D.markedEndFilter i,
      Λ x*(pe x-pz x/2)-a x=dot3 (d x) (vdiff x) := by
    filter_upwards [onE] with x hx
    let xx : U := ⟨x,tu hx⟩
    have xs : x∈c.source := ts hx
    have yt : c x∈c.target := c.map_source xs
    exact the_original_switched_positive_rim_and_the_same_native_Maxwell_remainder_are_exactly_the_same_contraction
      A U Uo sm E Z D.height Λ uSmooth p xx xs (sy _ yt) (pos _ yt)
  have rem := (actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero
    d vdiff B Bp dd vec).congr' (read.mono (fun _ r=>r.symm))
  obtain ⟨C,Cp,est⟩ := bounds
  have bound : ∀ᶠ x in D.markedEndFilter i,|pe x|≤C ∧ |pz x|≤C := by
    filter_upwards [onE,est] with x hx ec
    let xx : U := ⟨x,tu hx⟩
    have hE := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height E (fun _=>0) xx
    have hZ := actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height Z (fun _=>0) xx
    change pe x=E.pairing (D.height ∘ Subtype.val) xx at hE
    change pz x=Z.pairing (D.height ∘ Subtype.val) xx at hZ
    rw [hE,hZ]
    exact ec (tu hx)
  have er : ∀ᶠ x in D.markedEndFilter i,|Λ x*(pe x-pz x/2)-a x|≤1 :=
    rem.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1)
  refine ⟨2*C+1,B,Bp,?_,rem⟩
  filter_upwards [dd,bound,large,er] with x dg bd lp re
  refine ⟨?_,dg⟩
  have lp' : 0<Λ x := zero_lt_one.trans_le lp
  have pv : |pe x-pz x/2|≤2*C := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [bd.1,bd.2,Cp]
  have diff : |(Λ x*(pe x-pz x/2)-a x)/Λ x|≤1 := by
    rw [abs_div,abs_of_pos lp',div_le_one₀ lp']
    exact re.trans lp
  have de : a x/Λ x=(pe x-pz x/2)-(Λ x*(pe x-pz x/2)-a x)/Λ x := by
    field_simp [lp'.ne']
    ring
  rw [de]
  exact (abs_sub _ _).trans (add_le_add pv diff)

#print axioms the_original_switched_positive_rim_and_the_same_native_Maxwell_remainder_are_exactly_the_same_contraction
#print axioms the_same_measured_ADM_rim_and_its_actual_vanishing_native_vector_supply_both_true_growing_Dirac_flux_hypotheses
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
