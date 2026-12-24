import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_LIFT_PAYS_HEIGHT_FROM_SLOTS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_PHYSICAL_TUBE_IMPOSSIBLE_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
local notation "Q" => (ℝ × (B × ℝ))

namespace ClassificationInput

/-- The pointwise geometry expected of the original two-exponential
tube. All its coefficients are literal slots of its real written
pullback; there are no independently supplied path velocities. -/
structure FinitePhysicalTubePoint (H : ClassificationInput (M:=M) (S:=S))
    (Ψ : Q → M) (κ : ℝ → ℝ) (C lower amin amax : ℝ) (q : Q) where
  p : M
  source : Ψ q ∈ (extChartAt STModel p).source
  smooth : ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ Ψ) q
  injective : Injective (fderiv ℝ ((extChartAt STModel p) ∘ Ψ) q)
  a : ℝ
  a_min : amin ≤ a
  a_max : a ≤ amax
  slots :
    let x := extChartAt STModel p (Ψ q)
    let J := fderiv ℝ ((extChartAt STModel p) ∘ Ψ) q
    let N := J (horizonTubeR (B:=B))
    let U := J (horizonTubeS (B:=B))
    let W := fun b : B => J (horizonTubeB b)
    let L := chartB (coordTensor H.g p) x
    L N N = 0 ∧ L N U = a ∧ (∀ b, L N (W b) = 0) ∧
      0 < L N (writtenTime H.timeDirection p x) ∧
      |L U U + 2*a*κ q.1*q.2.2| ≤ C*q.2.2^2 ∧
      (∀ b, |L U (W b)| ≤ C*(q.2.2*‖b‖)) ∧
      ∀ b, lower*‖b‖^2 ≤ L (W b) (W b)

theorem finite_physical_tube_pointwise_geometry_yields_original_path_jets
    (H : ClassificationInput (M:=M) (S:=S))
    (Ψ : Q → M) (κ : ℝ → ℝ) (rb rr C lower amin amax : ℝ)
    (hDim : Module.finrank ℝ Q = Module.finrank ℝ SpaceTimeModel)
    (hMin : 0 < amin) (hC : 0 ≤ C) (hd : 0 < lower)
    (hData : ∀ q ∈ horizonGeneratorPositiveTube B rb rr,
      Nonempty (H.FinitePhysicalTubePoint Ψ κ C lower amin amax q))
    {p q : H.outside} (P : H.OriginalPiecewiseStrictPath p q) {a : ℝ}
    (f : ℝ → horizonGeneratorPositiveTube B rb rr) (ha : a ∈ Ioc (0:ℝ) 1)
    (hf : ContinuousOn f (Ico 0 a))
    (he : EqOn (Ψ ∘ Subtype.val ∘ f) P.c (Ico 0 a)) :
    ∃ dS dr : ℝ → ℝ, ∃ dβ : ℝ → B,
      ∀ s ∈ Ioo 0 a, s ∉ P.joints →
        let S := fun t => (f t).val.1
        let r := fun t => (f t).val.2.2
        let β := fun t => (f t).val.2.1
        let P₀ := horizonGeneratorAffineFactor κ (S s)
        let ζ := (P₀*dS s)⁻¹
        let u := r s/P₀
        HasDerivAt S (dS s) s ∧ HasDerivAt r (dr s) s ∧ HasDerivAt β (dβ s) s ∧ 0 < dS s ∧
          (dr s*ζ-κ (S s)*u)/P₀ ≤ ((C + C^2 / (lower / 2)) / (2 * amin))*u^2 - (lower / (4 * amax))*‖ζ • dβ s‖^2 := by
  classical
  let ℓ := Subtype.val ∘ f
  have hℓ : ContinuousOn ℓ (Ico 0 a) := continuous_subtype_val.comp_continuousOn hf
  have hT (s : ℝ) (hs : s ∈ Ioo 0 a) (hsJ : s ∉ P.joints) :
      ∃ v : Q, HasDerivAt ℓ v s ∧
        let P₀ := horizonGeneratorAffineFactor κ (ℓ s).1
        let ζ := (P₀*v.1)⁻¹
        let u := (ℓ s).2.2/P₀
        0 < v.1 ∧ (v.2.2*ζ-κ (ℓ s).1*u)/P₀ ≤
          ((C + C^2 / (lower / 2)) / (2 * amin))*u^2 - (lower / (4 * amax))*‖ζ • v.2.1‖^2 := by
    obtain ⟨geom⟩ := hData (ℓ s) (f s).property
    let e := extChartAt STModel geom.p
    let x := e (Ψ (ℓ s))
    let J := fderiv ℝ (e ∘ Ψ) (ℓ s)
    have hEq₀ : Ψ (ℓ s) = P.c s := he ⟨hs.1.le,hs.2⟩
    have hSrc : P.c s ∈ e.source := hEq₀ ▸ geom.source
    obtain ⟨v,hv,hvT⟩ := P.regular_lift_future_timelike_jet Ψ ℓ geom.p a s ha.2 hs hsJ
      hSrc hDim geom.smooth geom.injective hℓ he
    let O := e.target
    have hCone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction geom.p (Subset.refl O)
    have hx : x ∈ O := e.map_source geom.source
    obtain ⟨hN,hNU,hNB,hPast,hss,hB,hQ⟩ := geom.slots
    let L := chartB (coordTensor H.g geom.p) x
    let U := J (horizonTubeS (B:=B))
    let P₀ := horizonGeneratorAffineFactor κ (ℓ s).1
    let u := (ℓ s).2.2/P₀
    have hPos : 0 < P₀ := horizon_generator_affine_factor_positive κ _
    have hPu : P₀*u = (ℓ s).2.2 := by
      dsimp [u]
      field_simp [hPos.ne']
    let E := L U U + 2*geom.a*κ (ℓ s).1*(ℓ s).2.2
    have hss' : L U U = -2*geom.a*κ (ℓ s).1*(P₀*u)+E := by rw [hPu]; dsimp [E]; ring
    refine ⟨v,hv,?_⟩
    apply horizon_original_tube_velocity_pays_finite_height hCone hx J v geom.a P₀ (κ (ℓ s).1)
      u E C lower amin amax hPos hMin geom.a_min geom.a_max hC hd
      (chartB_symm H.g H.lorentz geom.p _) hN hNU hNB hPast hss'
    · rwa [hPu]
    · intro b
      rw [hPu]
      exact hB b
    · exact hQ
    · exact hvT
  let Z := {s : ℝ | s ∈ Ioo 0 a ∧ s ∉ P.joints}
  choose v hv using fun s : Z => hT s s.property.1 s.property.2
  let w := fun s : ℝ => if h : s ∈ Z then v ⟨s,h⟩ else 0
  refine ⟨fun s => (w s).1,fun s => (w s).2.2,fun s => (w s).2.1,?_⟩
  intro s hs hsJ
  have hz : s ∈ Z := ⟨hs,hsJ⟩
  have he₀ : w s = v ⟨s,hz⟩ := dite_eq_left hz
  obtain ⟨hV,hP⟩ := hv ⟨s,hz⟩
  dsimp only
  rw [he₀]
  exact ⟨hV.fst,hV.snd.snd,hV.snd.fst,hP⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.finite_physical_tube_pointwise_geometry_yields_original_path_jets
