import TOD4_TOD5_S1_ACTUAL_ACTUAL_LOCAL_TEMPORAL_MARGIN_CONSTRUCTS_THE_TRUE_NORMALIZED_VERTICAL_AND_ITS_ORIGINAL_AFFINE_CLOCK

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 2200000 in
/-- The same temporal scalar on the separated thickening gives
actual vertical curves on the same local source, with strictly
timelike future native physical velocity and the same affine
clock. The source label is explicitly carried by the chosen true
inverse chart throughout the short interval. -/
theorem actualS1_true_local_inverse_temporal_read_constructs_a_real_labelled_unit_clock_motion
    {X : Type*} [TopologicalSpace X]
    (E : OpenPartialHomeomorph X SpaceTimeModel) (x₀ : X) (X₀ : x₀∈E.source)
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (UT : U⊆E.target) (XU : E x₀∈U)
    (g a : Cov2) (τ : X→ℝ) (τS : ContDiffOn ℝ ∞ (τ∘E.symm) U)
    (W : SpaceTimeModel→SpaceTimeModel) (WS : ContDiffOn ℝ ∞ W U)
    (T : ∀ z∈U,chartB g z (W z) (W z)<0)
    (pos : ∀ z∈U,∀ w≠(0:SpaceTimeModel),0<chartB a z w w)
    (margin : ∀ z∈U,∀ u : SpaceTimeModel,chartB a z u u=1→chartB g z u u≤0→
      chartB g z u (W z)≤0→(1/2:ℝ)≤fderiv ℝ (τ∘E.symm) z u) :
    let Z := fun z=>(fderiv ℝ (τ∘E.symm) z (W z))⁻¹ •W z
    ∃ (V : Set X) (r : ℝ) (φ : X×ℝ→X),
      IsOpen V∧x₀∈V∧V⊆E.source∧0<r∧
      ContinuousOn φ (V×ˢIcc (-r) r) ∧
      (∀ x∈V,φ (x,0)=x) ∧
      ∀ (x : X) (_X : x∈V) (t : ℝ) (_T : t∈Ioo (-r) r),
        φ (x,t)∈E.source∧E (φ (x,t))∈U∧τ (φ (x,t))=τ x+t ∧
        HasDerivAt (fun s=>E (φ (x,s))) (Z (E (φ (x,t)))) t ∧
        chartB g (E (φ (x,t))) (Z (E (φ (x,t)))) (Z (E (φ (x,t))))<0 ∧
        chartB g (E (φ (x,t))) (Z (E (φ (x,t)))) (W (E (φ (x,t))))<0 := by
  intro Z
  obtain ⟨A,b,Φ,Ao,xA,b0,AU,ΦS,zero,run⟩ :=
    actualS1_original_temporal_half_margin_produces_short_true_vertical_flow_with_its_exact_clock
      g a U Uo (E x₀) XU (τ∘E.symm) τS W WS T pos margin
  let r := b/2
  have r0 : 0<r := half_pos b0
  have rb : r<b := half_lt_self b0
  let V := E.source∩E ⁻¹' A
  have Vo : IsOpen V := E.continuousOn.isOpen_inter_preimage E.open_source Ao
  let f (s : X×ℝ) := (E s.1,s.2)
  let φ := E.symm∘Φ∘f
  have fC : ContinuousOn f (V×ˢIcc (-r) r) :=
    ((E.continuousOn).comp continuous_fst.continuousOn (fun p P=>P.1.1)).prodMk continuous_snd.continuousOn
  have time (x : ℝ) (X : x∈Icc (-r) r) : x∈Ioo (-b) b :=
    ⟨(neg_lt_neg rb).trans_le X.1,X.2.trans_lt rb⟩
  have fR : MapsTo f (V×ˢIcc (-r) r) (A×ˢIoo (-b) b) := fun p P=>⟨P.1.2,time p.2 P.2⟩
  have eR : MapsTo (Φ∘f) (V×ˢIcc (-r) r) E.target := fun p P=>
    UT (run (E p.1) P.1.2 p.2 (Ioo_subset_Icc_self (time p.2 P.2))).1
  have φC : ContinuousOn φ (V×ˢIcc (-r) r) :=
    E.symm.continuousOn.comp (ΦS.continuousOn.comp fC fR) eR
  refine ⟨V,r,φ,Vo,⟨X₀,xA⟩,inter_subset_left,r0,φC,?_,?_⟩
  · intro x X
    change E.symm (Φ (E x,0))=x
    rw [zero (E x) X.2,E.left_inv X.1]
  · intro x X t T'
    have native (s : ℝ) (S : s∈Ioo (-b) b) :
        E (φ (x,s))=Φ (E x,s) :=
      E.right_inv (UT (run (E x) X.2 s (Ioo_subset_Icc_self S)).1)
    have TT : t∈Ioo (-b) b := time t (Ioo_subset_Icc_self T')
    obtain ⟨U',jet,time₀,P,R⟩ := run (E x) X.2 t (Ioo_subset_Icc_self TT)
    have T₀ : τ (φ (x,t))=τ x+t := by
      change τ (E.symm (Φ (E x,t)))=τ x+t
      change τ (E.symm (Φ (E x,t)))=τ (E.symm (E x))+t at time₀
      rwa [E.left_inv X.1] at time₀
    have N : (fun s=>E (φ (x,s)))=ᶠ[𝓝 t](fun s=>Φ (E x,s)) :=
      (isOpen_Ioo.eventually_mem TT).mono native
    refine ⟨E.map_target (UT U'),by rw [native t TT]; exact U',T₀,?_,?_,?_⟩
    · rw [native t TT]
      exact jet.congr_of_eventuallyEq N
    · rw [native t TT]
      exact P
    · rw [native t TT]
      exact R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_local_inverse_temporal_read_constructs_a_real_labelled_unit_clock_motion
