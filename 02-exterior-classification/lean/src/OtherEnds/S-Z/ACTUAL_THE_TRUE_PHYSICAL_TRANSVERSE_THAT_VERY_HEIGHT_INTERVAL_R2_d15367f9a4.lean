import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_RADIAL_EXP_WRITTEN_ARC_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



theorem ClassificationInput.other_end_actual_every_admitted_normal_segment_of_the_second_exponential_owns_a_written_affine_geodesic_in_its_real_unscaled_height
    (H:ClassificationInput (M:=M) (S:=S)) (j b:M) (N:TVec b) (hb:b∈(extChartAt STModel j).source)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g j) (extChartAt STModel j).target o)
    (d:ℝ) (hd:0<d) (hAdm:∀ r:ℝ,|r|≤d → phaseIn j (b,r • N)∈A.domain):
    ∃ c:ℝ→GeodesicState, TrueGeodesicArc (coordTensor H.g j) (extChartAt STModel j).target c (Icc (-d) d) ∧
      c 0=phaseIn j (b,N) ∧ ∀ r∈Icc (-d) d,
        H.actualExpBase (b,r • N)∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (H.actualExpBase (b,r • N))=(c r).1 := by
  let e:=extChartAt STModel j
  let u:=phaseIn j (b,d • N)
  let c:=fun t:ℝ => geodesicStateScale d⁻¹ (A.unitArc u (d⁻¹*t))
  have h0:d≠0:=hd.ne'
  have hu:u∈A.domain:=hAdm d (by rw [abs_of_pos hd])
  have huO:phaseOut j u=(b,d • N):=phaseOut_in j hb
  have hs(t:ℝ):geodesicStateScale t u=phaseIn j (b,(t*d) • N):=by
    apply Prod.ext
    · rfl
    · change t • chartForward j b (d • N)=chartForward j b ((t*d) • N)
      rw [(chartForward j b).map_smul d N,(chartForward j b).map_smul (t*d) N,smul_smul]
  have hAdm'(t:ℝ)(ht:t∈Icc (-1:ℝ) 1):geodesicStateScale t u∈A.domain:=by
    rw [hs];apply hAdm
    rw [abs_mul,abs_of_pos hd];simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr ht) hd.le
  have hSpray:=actualWritten_regularSpray H.g H.g_smooth H.lorentz j (Subset.refl e.target)
  obtain ⟨hE,hArc⟩:=H.actual_canonical_radial_exp_written_arc j A (Subset.refl _) hSpray hu (Icc (-1:ℝ) 1) (Subset.refl _) hAdm'
  have hMap:MapsTo (fun t:ℝ => d⁻¹*t) (Icc (-d) d) (Icc (-1:ℝ) 1):=by
    intro t ht
    change -1≤d⁻¹*t ∧ d⁻¹*t≤1
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hd).mpr (by linarith [ht.1]),(div_le_iff₀ hd).mpr (by simpa only [one_mul] using ht.2)⟩
  refine ⟨c,trueGeodesicArc_scale _ _ _ _ _ d⁻¹ hArc hMap,?_,?_⟩
  · dsimp only [c];rw [mul_zero,A.unitArc_zero,hs,inv_mul_cancel₀ h0,one_smul]
  · intro r hr
    have he:(d⁻¹*r)*d=r:=by field_simp
    have ho:phaseOut j (geodesicStateScale (d⁻¹*r) u)=(b,r • N):=by
      rw [phaseOut_geodesicStateScale_true_tangent,huO]
      change (b,(d⁻¹*r) • (d • N))=(b,r • N)
      rw [smul_smul,he]
    have h':=hE (d⁻¹*r) (hMap hr)
    change H.actualExpBase (phaseOut j (geodesicStateScale (d⁻¹*r) u))∈e.source ∧ e (H.actualExpBase (phaseOut j (geodesicStateScale (d⁻¹*r) u)))=(A.unitArc u (d⁻¹*r)).1 at h'
    rw [ho] at h'
    exact h'
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_admitted_normal_segment_of_the_second_exponential_owns_a_written_affine_geodesic_in_its_real_unscaled_height
