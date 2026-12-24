import RAY_ACTUAL_GRAM_AREA_MONOTONE
import GEODESIC_ACTUAL_SPHERE_SCREEN_R2

namespace EMClassification
noncomputable section

def gramScreenFst (B : ChartBilinear) (J : SpaceTimeModel) : SpaceTimeModel :=
  (Real.sqrt (B J J))⁻¹ • J

def gramScreenSnd (B : ChartBilinear) (J K : SpaceTimeModel) : SpaceTimeModel :=
  (Real.sqrt (B K K - B J K * B J K / B J J))⁻¹ • (K - (B J K / B J J) • J)

def gramScreenSndJet (B : ChartBilinear) (J K P Q : SpaceTimeModel) : SpaceTimeModel :=
  (Real.sqrt (B K K - B J K * B J K / B J J))⁻¹ • (Q - (B J K / B J J) • P)

theorem gramScreen_second_sq (B : ChartBilinear) (J K : SpaceTimeModel)
    (hs : B K J = B J K) (ha : 0 < B J J) :
    B (K - (B J K / B J J) • J) (K - (B J K / B J J) • J) =
      B K K - B J K * B J K / B J J := by
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hs]
  field_simp [ha.ne']; ring

theorem gramScreen_normalize (B : ChartBilinear) {k J K : SpaceTimeModel}
    (hs : B K J = B J K) (hJ : B k J = 0) (hK : B k K = 0)
    (ha : 0 < B J J) (he : 0 < B K K - B J K * B J K / B J J) :
    LightScreen B k (gramScreenFst B J) (gramScreenSnd B J K) := by
  let u := Real.sqrt (B J J)
  let v := Real.sqrt (B K K - B J K * B J K / B J J)
  have hu : 0 < u := Real.sqrt_pos.2 ha
  have hv : 0 < v := Real.sqrt_pos.2 he
  have hu' : u*u = B J J := Real.mul_self_sqrt ha.le
  have hv' : v*v = B K K - B J K * B J K / B J J := Real.mul_self_sqrt he.le
  change LightScreen B k (u⁻¹ • J) (v⁻¹ • (K - (B J K / B J J) • J))
  constructor
  · simp only [map_smul,hJ,smul_zero]
  · simp only [map_sub,map_smul,hJ,hK,smul_zero,sub_zero]
  · simp only [map_smul,smul_apply,smul_eq_mul,← hu']
    field_simp [hu.ne']
  · simp only [map_smul,smul_apply,smul_eq_mul,
      gramScreen_second_sq _ _ _ hs ha,← hv']
    field_simp [hv.ne']
  · simp only [map_smul,smul_apply,map_sub,smul_eq_mul]
    field_simp [ha.ne']; ring

theorem gramScreen_trace (B : ChartBilinear) (J K P Q : SpaceTimeModel)
    (hs : ∀ x y, B x y = B y x)
    (ha : 0 < B J J) (he : 0 < B K K - B J K * B J K / B J J) :
    B ((Real.sqrt (B J J))⁻¹ • P) (gramScreenFst B J) +
      B (gramScreenSndJet B J K P Q) (gramScreenSnd B J K) =
    B J P / B J J +
      (B K Q - (B J K / B J J) * (B K P + B J Q) + (B J K / B J J)^2 * B J P) /
        (B K K - B J K * B J K / B J J) := by
  let u := Real.sqrt (B J J)
  let v := Real.sqrt (B K K - B J K * B J K / B J J)
  have hu : 0 < u := Real.sqrt_pos.2 ha
  have hv : 0 < v := Real.sqrt_pos.2 he
  have hu' : u*u = B J J := Real.mul_self_sqrt ha.le
  have hv' : v*v = B K K - B J K * B J K / B J J := Real.mul_self_sqrt he.le
  have hPJ := hs P J
  have hPK := hs P K
  have hQJ := hs Q J
  have hQK := hs Q K
  let c := B J K / B J J
  change B (u⁻¹ • P) (u⁻¹ • J) + B (v⁻¹ • (Q-c • P)) (v⁻¹ • (K-c • J)) =
    B J P / B J J + (B K Q - c * (B K P + B J Q) + c^2 * B J P) /
      (B K K - B J K * B J K / B J J)
  rw [← hv',← hu']
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hPJ,hPK,hQJ,hQK]
  field_simp [hu.ne',hv.ne']; ring

end
end EMClassification

#print axioms EMClassification.gramScreen_second_sq
#print axioms EMClassification.gramScreen_normalize
#print axioms EMClassification.gramScreen_trace
