import C30RSeatEndsPureComponentChartCharge

open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff

namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section

/-- The unshifted and shifted angular integrals in the degree count use the
same density on the same true inverse branch of b.  The chart determinant is
taken only for b; the map y ↦ P(-h(r,y),y) need not even be locally injective.
In particular, neither a positive reference mass, a warped mass, nor an L¹
bound on the signed recut integrand is an additional input. -/
theorem one_actual_reference_chart_pays_its_own_unweighted_and_signed_recut_unit_masses_with_one_common_density
    {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    (P : ℝ → C → C) (idP : ∀ y, P 0 y = y)
    (A : ActualOriginalAngleMetricAtlas C) (ν : Measure C)
    (price : SamePhysicalReferenceChartCount P A ν)
    (a b : ℝ) (ab : a < b) (h v : ℝ × C → ℝ)
    (hc : ContinuousOn h {z | z.1 ∈ Ioo a b})
    (vc : ContinuousOn v {z | z.1 ∈ Ioo a b})
    (Yh : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun t => h (r, P t y)) (v (r,y)) 0)
    (p : C) (T : OpenPartialHomeomorph (ℝ × C) SpaceModel)
    (room : ∀ x ∈ T.source, x.2 ∈ (A.chart p).source ∧ x.1 ∈ Ioo a b)
    (smooth : ContDiffOn ℝ ∞ (fun z => T ((originalEndTrueAngularProductRoom A p).symm z))
        (((originalEndTrueAngularProductRoom A p).symm.trans T).source))
    (f : SpaceModel → ℝ) (fc : Continuous f) (K : Set SpaceModel) (kc : IsCompact K)
    (kt : K ⊆ T.target) (off : ∀ z ∉ K, f z = 0) (one : (∫ z, f z) = 1) :
    let W := fun z : ℝ × C => (z.1, P (-h z) z.2)
    let μ := (volume : Measure ℝ).prod ν
    ∃ g : ℝ × C → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ x ∉ T.symm '' K, g x = 0) ∧
      (∀ x ∈ T.source, g x =
        |(fderiv ℝ (fun z => T ((originalEndTrueAngularProductRoom A p).symm z))
          (originalEndTrueAngularProductRoom A p x)).det| * f (T x) /
           A.realDensity p (A.chart p x.2)) ∧
      Integrable g μ ∧ (∫ x, g x ∂μ) = 1 ∧
      Integrable (fun x => (1-v x) * g (W x)) μ ∧
      (∫ x, (1-v x) * g (W x) ∂μ) = ∫ x, g x ∂μ := by
  classical
  intro W μ
  obtain ⟨g, gc, gk, gz, gT, shifted⟩ :=
    price a b ab h v hc vc Yh p T room smooth f fc K kc kt off
  let zf : ℝ × C → ℝ := fun _ => 0
  have zc : ContinuousOn zf {z | z.1 ∈ Ioo a b} := continuousOn_const
  have zd : ∀ r ∈ Ioo a b, ∀ y,
      HasDerivAt (fun t => zf (r, P t y)) (zf (r,y)) 0 := by
    intro r _ y
    exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  obtain ⟨g₀, _, _, zero₀, form₀, bare⟩ :=
    price a b ab zf zf zc zc zd p T room smooth f fc K kc kt off
  have same : g₀ = g := by
    funext x
    by_cases xt : x ∈ T.source
    · exact (form₀ x xt).trans (gT x xt).symm
    · have xk : x ∉ T.symm '' K := by
        rintro ⟨z, zk, rfl⟩
        exact xt (T.map_target (kt zk))
      exact (zero₀ x xk).trans (gz x xk).symm
  rw [same] at bare
  have plain : (∫ x, g x ∂μ) = 1 := by
    simpa [zf, μ, idP] using bare.trans one
  have recut : (∫ x, (1 - v x) * g (W x) ∂μ) = 1 :=
    shifted.trans one
  have sumL1 {k : ℝ × C → ℝ} (hk : (∫ x, k x ∂μ) = 1) : Integrable k μ := by
    by_contra bad
    have hz : (∫ x, k x ∂μ) = 0 := integral_undef bad
    exact zero_ne_one (hz.symm.trans hk)
  exact ⟨g,gc,gk,gz,gT,sumL1 plain,plain,sumL1 recut,recut.trans plain.symm⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_reference_chart_pays_its_own_unweighted_and_signed_recut_unit_masses_with_one_common_density
