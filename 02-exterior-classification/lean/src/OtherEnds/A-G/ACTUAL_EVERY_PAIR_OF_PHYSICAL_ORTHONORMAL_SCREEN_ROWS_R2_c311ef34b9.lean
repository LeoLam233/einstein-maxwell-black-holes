import TOD6_OTHER_END_ACTUAL_THE_SQUARE_OF_EVERY_TRUE_HORIZON_TANGENT_IS_THE_SUM_OF_ITS_TWO_ORIGINAL_NORMALIZED_SCREEN_PAIRINGS_SQUARED_R3
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_OTHER_END_ACTUAL_THE_TRUE_REFLECTED_AUXILIARY_SQUARE_OF_ANY_SMOOTH_FUTURE_NULL_PHYSICAL_FIELD_IS_POSITIVE_AND_SMOOTH_IN_EVERY_NATIVE_CHART_WHERE_THE_OBSERVER_IS_TIMELIKE_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_physical_bilinear_form_on_an_actual_null_tangent_hyperplane_is_exactly_the_Euclidean_pairing_of_its_two_genuine_screen_readings
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (k X Y:TVec p)
    (ne:k≠0) (null:H.g p k k=0) (sc:LightScreen (H.g p) k X Y) (u v:TVec p)
    (ku:H.g p k u=0) (kv:H.g p k v=0):
    H.g p u v=H.g p X u*H.g p X v + H.g p Y u*H.g p Y v:=by
  have sym(u v:TVec p):H.g p u v=H.g p v u:=actualMetric_symmetry H.g H.lorentz p u v
  have nz:H.g p k (H.timeDirection p)≠0:=fun eq=>
    (not_le_of_gt (H.timelike_direction p)) (actualLorentz_causalPerp_nonnegative H.g H.lorentz p k (H.timeDirection p) ne null.le eq)
  let make (B:ChartBilinear) (K U V Z:SpaceTimeModel):SpaceTimeModel:=
    let w:=(B K Z)⁻¹ • Z
    w-(B U w) • U-(B V w) • V
  have existsN(B:ChartBilinear)(K U V Z:SpaceTimeModel)(h:LightScreen B K U V)
      (sym:∀a b,B a b=B b a)(cross:B K Z≠0):
      B K (make B K U V Z)=1 ∧ B U (make B K U V Z)=0 ∧ B V (make B K U V Z)=0:=by
    let w:=(B K Z)⁻¹ • Z
    have kw:B K w=1:=by dsimp only [w];rw [map_smul,smul_eq_mul,inv_mul_cancel₀ cross]
    change B K (w-(B U w) • U-(B V w) • V)=1 ∧ B U (w-(B U w) • U-(B V w) • V)=0 ∧ B V (w-(B U w) • U-(B V w) • V)=0
    simp only [map_sub,map_smul,smul_eq_mul,kw,h.kX,h.kY,h.XX,h.YY,h.XY,sym V U,mul_zero,mul_one,sub_zero,sub_self]
    all_goals exact ⟨True.intro,True.intro,True.intro⟩
  let N:TVec p:=make (H.g p) k X Y (H.timeDirection p)
  obtain ⟨kn,xn,yn⟩:=existsN (H.g p) k X Y (H.timeDirection p) sc sym nz
  have Q(a:TVec p)(perp:H.g p k a=0):H.g p a a=(H.g p X a)^2+(H.g p Y a)^2:=
    (sc.the_physical_null_tangent_square_is_the_sum_of_its_two_true_screen_rows_squared sym null (n:=N) kn xn yn a perp).1
  have kuv:H.g p k (u+v)=0:=by rw [map_add,ku,kv,add_zero]
  have both:=Q (u+v) kuv
  simp only [map_add,add_apply] at both
  rw [sym v u,Q u ku,Q v kv] at both
  nlinarith only [both]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_physical_bilinear_form_on_an_actual_null_tangent_hyperplane_is_exactly_the_Euclidean_pairing_of_its_two_genuine_screen_readings
