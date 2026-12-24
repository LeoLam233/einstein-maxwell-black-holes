import _native_ldh_flux_15.C30RSeatFluxFaceLapseSplit
import _native_ldh_flux_15.C30RSeatFluxFaceClockRank
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

theorem every_spacetime_vector_decomposes_into_the_regular_unit_normal_of_its_three_dimensional_positive_graph_and_a_unique_section_tangent
    (m:ChartBilinear)(J:V→L[ℝ]E)(n:E)(unit:m n n= -1)(orth:∀v:V,m n (J v)=0)
    (pos:∀v:V,v≠0→0<m (J v) (J v))(T:E):∃!v:V,T=(-m n T) • n+J v:=by
  let A:ℝ×V→L[ℝ]E:=(ContinuousLinearMap.fst ℝ ℝ V).smulRight n+J.comp (ContinuousLinearMap.snd ℝ ℝ V)
  have ar(x:ℝ×V):A x=x.1 • n+J x.2:=rfl
  have pair(s:ℝ)(v:V):m n (s • n+J v)= -s:=by
    rw [map_add,map_smul,orth,unit]; simp
  have inj:Injective J:=by
    intro x y h
    by_contra ne
    have p:=pos (x-y) (sub_ne_zero.mpr ne)
    rw [map_sub,h,sub_self,map_zero] at p
    simpa using p
  have inject:Injective A:=by
    intro x y eq
    have v:=congrArg (m n) eq
    rw [ar,ar,pair,pair,neg_inj] at v
    rw [ar,ar,v] at eq
    exact Prod.ext v (inj (add_left_cancel eq))
  have dim:Module.finrank ℝ (ℝ×V)=Module.finrank ℝ E:=by
    simp [SpaceModel,SpaceTimeModel,Module.finrank_prod]
  have surj:Surjective A:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.toLinearMap) dim).mp inject
  obtain ⟨⟨s,v⟩,h⟩:=surj T
  rw [ar] at h
  have decomposition : T = (-m n T) • n + J v := by rw [←h,pair,neg_neg]
  exact ⟨v, decomposition, fun y hy => inj (add_left_cancel (hy.symm.trans decomposition))⟩

theorem the_lapse_of_the_same_ambient_unit_normal_and_same_original_clock_is_exactly_the_intrinsic_Killing_Gram_difference
    (B:ChartBilinear)(T:E)(dt:E→L[ℝ]ℝ)(d:ℝ)(dz:d≠0)(nz:1+B T T≠0)(bs:∀a b,B a b=B b a)
    (one:dt T=1)(J:V→L[ℝ]E)(flat:∀v:V,dt (J v)=0)(n:E):
    let r:=actualNativeFiniteFaceRankMetric B T d 1
    let m:=knActualOriginalSectionTransformedMetricCLM B T dt d
    let k:=(1+B T T)/d
    let N:= -m n T
    (∀v:V,v≠0→0<r (J v) (J v)) → m n n= -1 → (∀v:V,m n (J v)=0) →
      N^2=actualFiniteFaceLapseSquareRead r J T k:=by
  intro r m k N pos unit ortho
  let A:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d
  have ms(v w:E):m v w=m w v:=congrArg (d*·) (bs (A v) (A w))
  have rs:∀v w,r v w=r w v:=actual_native_the_same_finite_face_rank_metric_is_symmetric B T d 1 bs
  obtain ⟨_,_,tanrow,kt,kk⟩:=the_true_section_clock_changes_only_the_Killing_column_of_its_genuine_finite_face_tangent_frame B T dt d dz nz bs one J flat
  have pp(v:V)(ne:v≠0):0<m (J v) (J v):=(pos v ne).trans_eq (tanrow v v).symm
  obtain ⟨v,hit,_⟩:=every_spacetime_vector_decomposes_into_the_regular_unit_normal_of_its_three_dimensional_positive_graph_and_a_unique_section_tangent m J n unit ortho pp T
  change T=N • n+J v at hit
  let X:=faceSourceShift r J T k
  have mr(w:V):m T (J w)=m (J v) (J w):=by
    calc
      _=m (N • n+J v) (J w):=congrArg (fun z=>m z (J w)) hit
      _=_:=by simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,ortho,mul_zero,zero_add]
  have sameShiftRow (w : V) :r (J X) (J w)=r (J v) (J w):=
    (genuine_spacelike_graph_solves_its_actual_mixed_Killing_row_with_no_extra_shift r J T k rs pos w).trans ((kt w).symm.trans ((mr w).trans (tanrow v w)))
  have xv:X=v:=by
    by_contra ne
    have h:=pos (X-v) (sub_ne_zero.mpr ne)
    have o:r (J (X-v)) (J (X-v))=0:=by
      calc
        _=r (J X - J v) (J (X-v)) := congrArg (fun a => r a (J (X-v))) (map_sub J X v)
        _=r (J X) (J (X-v)) - r (J v) (J (X-v)) :=
          congrArg (fun a : E →L[ℝ] ℝ => a (J (X-v))) (map_sub r (J X) (J v))
        _=0:=sub_eq_zero.mpr (sameShiftRow (X-v))
    linarith only [h,o]
  have normal_mixed:m (J v) n=0:=(ms _ _).trans (ortho _)
  have tangent_self : m (J v) (J v) = r (J v) (J v) := tanrow v v
  have tt:m T T= -N^2+r (J v) (J v):=by
    calc
      _=m (N • n+J v) (N • n+J v):=congrArg₂ (fun x y=>m x y) hit hit
      _=_:=by
        simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,unit,ortho,normal_mixed,tangent_self] <;> ring
  change N^2=r (J X) (J X)-k^2*r T T
  have krow : m T T = k^2 * r T T := kk
  rw [xv, ← krow, tt]
  ring

#print axioms the_lapse_of_the_same_ambient_unit_normal_and_same_original_clock_is_exactly_the_intrinsic_Killing_Gram_difference
end
end EMClassification.Tod3.C30RSeatFlux
