import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_RADIAL_EXP_WRITTEN_ARC_R5
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Retain the genuine normal N in the physical tube. Only the
auxiliary unit arc is launched with a small multiple εN, and the
affine radial coordinate is recovered exactly by the inverse scale. -/
theorem actual_canonical_radial_exp_real_normal
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target) (hG : RegularSpray (coordTensor H.g p) O)
    (x N : SpaceTimeModel) (ε : ℝ) (hε : 0 < ε)
    (hA : ∀ r ∈ Icc (-ε) ε, (x,r • N) ∈ A.domain) :
    let e := extChartAt STModel p
    let γ := fun r => H.actualExpBase (e.symm x,r • mfderiv STModel STModel e.symm x N)
    ∃ q : ℝ → GeodesicState, q 0 = (x,N) ∧
      TrueGeodesicArc (coordTensor H.g p) O q (Icc (-ε) ε) ∧
      ∀ r ∈ Icc (-ε) ε, γ r ∈ e.source ∧ e (γ r) = (q r).1 := by
  dsimp only
  let e := extChartAt STModel p
  let u : GeodesicState := (x,ε • N)
  have hu : u ∈ A.domain := hA ε ⟨neg_le_self hε.le,le_rfl⟩
  let c := A.unitArc u
  let q := fun r => geodesicStateScale ε⁻¹ (c (ε⁻¹*r))
  have hScale : MapsTo (fun r : ℝ => ε⁻¹*r) (Icc (-ε) ε) (Icc (-1:ℝ) 1) := by
    intro r hr
    refine ⟨?_,?_⟩
    · change -1 ≤ ε⁻¹ * r
      rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hε,neg_one_mul]
      exact hr.1
    · change ε⁻¹ * r ≤ 1
      rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ hε,one_mul]
      exact hr.2
  have hq := trueGeodesicArc_scale (coordTensor H.g p) O c _ _ ε⁻¹ (A.unitArc_true hu) hScale
  refine ⟨q,?_,hq,?_⟩
  · change geodesicStateScale ε⁻¹ (A.unitArc u (ε⁻¹*0)) = (x,N)
    rw [mul_zero,A.unitArc_zero,geodesicStateScale_apply]
    change (x,ε⁻¹ • ε • N) = (x,N)
    rw [inv_smul_smul₀ hε.ne']
  · intro r hr
    let w : GeodesicState := (x,r • N)
    have hw : w ∈ A.domain := hA r hr
    have he : geodesicStateScale (ε⁻¹*r) u = w := by
      rw [geodesicStateScale_apply]
      change (x,(ε⁻¹*r) • ε • N) = (x,r • N)
      congr 1
      rw [smul_smul]
      congr 1
      field_simp [hε.ne']
    have hw' : (e.symm x,r • mfderiv STModel STModel e.symm x N) = phaseOut p w := by
      apply Prod.ext
      · rfl
      · exact (map_smul _ _ _).symm
    have hPos : H.actualExpBase (phaseOut p w) = e.symm (q r).1 := by
      change H.actualExpBase (phaseOut p w) = e.symm (c (ε⁻¹*r)).1
      rw [H.actualExpBase_eq_written_launch p A hO hw,← he,
        A.exp_radial_eq_true_unitArc hG hu (hScale hr) (he.symm ▸ hw)]
    have hTr : (q r).1 ∈ e.target := hO (hq r hr).1
    change H.actualExpBase (e.symm x,r • mfderiv STModel STModel e.symm x N) ∈ e.source ∧
      e (H.actualExpBase (e.symm x,r • mfderiv STModel STModel e.symm x N)) = (q r).1
    have hPos' := (congrArg H.actualExpBase hw').trans hPos
    exact ⟨hPos'.symm ▸ e.map_target hTr, (congrArg e hPos').trans (e.right_inv hTr)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_canonical_radial_exp_real_normal
