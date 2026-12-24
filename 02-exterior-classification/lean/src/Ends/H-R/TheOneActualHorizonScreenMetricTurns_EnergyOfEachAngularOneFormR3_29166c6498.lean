import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_SCREEN_MAXWELL_HODGE_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_MAXWELL_WEDGE
open Set Filter Function Matrix
open scoped BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4 EMClassification.WedgeEdge
noncomputable section

/-- The metric Hodge operator in the actual inherited coordinates, not a
star computed in an independently chosen Euclidean angular frame. -/
def originalMaterialScreenStarLinear (a b c:SpaceTimeModel→ℝ)(x:SpaceTimeModel):
 (Fin 2→ℝ)→ₗ[ℝ](Fin 2→ℝ) where
 toFun:=actualNHScreenPhysicalHodge a b c x
 map_add':=by intro u v;unfold actualNHScreenPhysicalHodge;rw [Matrix.mulVec_add,Matrix.mulVec_add,smul_add]
 map_smul':=by
   intro s u;unfold actualNHScreenPhysicalHodge
   rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
   change _ • (s • _)=s • (_ • _)
   rw [smul_comm]

theorem the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area
 (a b c:SpaceTimeModel→ℝ)(x:SpaceTimeModel)(det:0<gncScreenDet (a x) (b x) (c x)):
 let ρ:=actualNHScreenDensity a b c x;let E:=originalMaterialScreenStarLinear a b c x
 (∀u:Fin 2→ℝ,E (E u)= -u) ∧
 ∀u v:Fin 2→ℝ,actualNHScreenWedge (E u) v =
  -ρ*(∑i:Fin 2,∑j:Fin 2,actualNHScreenInverse a b c x i j*u i*v j):=by
 intro ρ E
 have ht:0<ρ:=Real.sqrt_pos.mpr det
 have detsq:ρ^2=gncScreenDet (a x) (b x) (c x):=Real.sq_sqrt det.le
 have detreal:ρ^2=a x*c x-b x*b x:=by simpa only [gncScreenDet,pow_two] using detsq
 have read(u:Fin 2→ℝ):
    E u 0=(b x*u 0-a x*u 1)/ρ ∧ E u 1=(c x*u 0-b x*u 1)/ρ:=by
   constructor <;>
    simp [E,originalMaterialScreenStarLinear,actualNHScreenPhysicalHodge,actualNHScreenCov,actualNHScreenAlternation,Matrix.mulVec,Matrix.vecMul,Matrix.transpose_apply,dotProduct,Fin.sum_univ_two,ρ,div_eq_inv_mul] <;> first | (left; ring) | ring
 have d0:gncScreenDet (a x) (b x) (c x)≠0:=det.ne'
 constructor
 · intro u;funext i
   fin_cases i
   · change E (E u) 0= -u 0
     rw [(read (E u)).1,(read u).1,(read u).2]
     field_simp [ht.ne'];linear_combination (u 0)*detreal
   · change E (E u) 1= -u 1
     rw [(read (E u)).2,(read u).1,(read u).2]
     field_simp [ht.ne'];linear_combination (u 1)*detreal
 · intro u v
   unfold actualNHScreenWedge
   rw [(read u).1,(read u).2]
   simp only [Fin.sum_univ_two]
   change _= -ρ*((c x/(gncScreenDet (a x) (b x) (c x))*u 0*v 0+ -b x/(gncScreenDet (a x) (b x) (c x))*u 0*v 1)+(-b x/(gncScreenDet (a x) (b x) (c x))*u 1*v 0+a x/(gncScreenDet (a x) (b x) (c x))*u 1*v 1))
   rw [←detsq]
   field_simp [ht.ne'];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area
