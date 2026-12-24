import TOD6_HORIZON_GENERATOR_ACTUAL_OUTSIDE_DEFINING_AFFINE_GERM_R6

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S P : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [TopologicalSpace P]

/-- The actual chart representation and actual radial tangent jet
produce all negative defining derivative data on a single frame
neighborhood. The defining function remains the original horizon graph. -/
theorem horizon_actual_local_tube_side_from_written_radial_jet
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (p₀ : P)
    (Ψ : ℝ × P → M) (Y W : ℝ × P → SpaceTimeModel)
    (hY : ContinuousAt Y (0,p₀)) (hY₀ : Y (0,p₀) = 0)
    (hW : ContinuousAt W (0,p₀))
    (hRep : ∀ᶠ q in 𝓝 ((0:ℝ),p₀), Ψ q =
      (extChartAt STModel p).symm (extChartAt STModel p p + D.L (Y q)))
    (hJet : ∀ᶠ q in 𝓝 ((0:ℝ),p₀),
      HasDerivAt (fun t => Y (t,q.2)) (W q) q.1)
    (hDeriv : ∀ᶠ q in 𝓝 ((0:ℝ),p₀),
      DifferentiableAt ℝ (horizonActualGraphDefining D.b) (Y q))
    (hCont : ContinuousAt (fderiv ℝ (horizonActualGraphDefining D.b)) 0)
    (hNeg : fderiv ℝ (horizonActualGraphDefining D.b) 0 (W (0,p₀)) < 0)
    (hZero : ∀ᶠ z in 𝓝 p₀, horizonActualGraphDefining D.b (Y (0,z)) = 0) :
    ∃ f d : ℝ × P → ℝ,
      (∀ᶠ q in 𝓝 ((0:ℝ),p₀),
        (Ψ q ∈ H.outside ↔ f q < 0) ∧
        HasDerivAt (fun t => f (t,q.2)) (d q) q.1 ∧ d q < 0) ∧
      ∀ᶠ z in 𝓝 p₀, f (0,z) = 0 := by
  let f := horizonActualGraphDefining D.b ∘ Y
  let d := fun q => fderiv ℝ (horizonActualGraphDefining D.b) (Y q) (W q)
  have hCont' := (hCont.comp_of_eq hY hY₀).clm_apply hW
  have hSign : ∀ᶠ q in 𝓝 ((0:ℝ),p₀), d q < 0 := by
    apply hCont'.preimage_mem_nhds (Iio_mem_nhds _)
    simpa only [d,Function.comp_apply,hY₀] using hNeg
  have hSide := (hY₀ ▸ hY.tendsto).eventually D.original_horizon_outside_defining_affine_germ
  refine ⟨f,d,?_,hZero⟩
  filter_upwards [hRep,hSide,hJet,hDeriv,hSign] with q hq houtside hj hd hn
  exact ⟨by rw [hq]; exact houtside, hd.hasFDerivAt.comp_hasDerivAt q.1 hj, hn⟩

end
end EMClassification
#print axioms EMClassification.horizon_actual_local_tube_side_from_written_radial_jet
