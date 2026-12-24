import C30RTod6AnArbitraryActualPositiveSpatialThreeBlockAndNegativePhysicalDeterminantProduceTheFullLorentzFrameAndTheTrueNegativeInverseTimeColumnWithoutAnyNearEuclideanSourceAssumption
import C30RTod6TheTwoActualPhysicalNullRulersCarryTheJointClosedEndpointSharpMetricItsOriginalReflectionAndItsOwnPositiveFieldIntoTheRegularPDERoomAtOnce

namespace EMClassification.C30RSeatEnds
open Set Function Metric Matrix TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "R4"=> Matrix Ix4 Ix4 ℝ
local notation "P"=> Icc (0:ℝ) 1

private def good (G:R4):Prop:=
 G.det<0 ∧ G 0 0<0 ∧ ∀x:V,x∈sphere 0 1→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) x.ofLp

private theorem oneNativeSpatialQuadraticIsContinuous :
 Continuous (fun p:R4×V=>spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric p.1) p.2.ofLp):=by
 have mat(k l:Ix3):Continuous (fun p:R4×V=>p.1 k.succ l.succ):=
   (continuous_apply l.succ).comp ((continuous_apply k.succ).comp continuous_fst)
 have col(k:Ix3):Continuous (fun p:R4×V=>p.2 k):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) k).comp continuous_snd
 change Continuous (fun p:R4×V=>∑i:Ix3,∑j:Ix3,p.1 i.succ j.succ*p.2 i*p.2 j)
 exact continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>((mat i j).mul (col i)).mul (col j)))

private theorem oneNativeOpenGoodSet : IsOpen {G:R4|good G}:=by
 rw [isOpen_iff_mem_nhds]
 intro G h
 let f:R4×V→ℝ:=fun p=>spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric p.1) p.2.ofLp
 have fo:IsOpen (f ⁻¹' Ioi 0):=isOpen_Ioi.preimage oneNativeSpatialQuadraticIsContinuous
 have all:({G}:Set R4)×ˢ(sphere (0:V) 1)⊆f ⁻¹' Ioi 0:=by rintro ⟨Q,x⟩ ⟨hq,hx⟩;have q:Q=G:=hq;subst Q;exact h.2.2 x hx
 obtain ⟨A,B,ao,_,ga,inside,ab⟩:=generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:V) 1) fo all
 have pos:∀ᶠ K in 𝓝 G,∀x:V,x∈sphere 0 1→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric K) x.ofLp:=by
   filter_upwards [ao.mem_nhds (ga (mem_singleton G))] with K hK
   intro x hx
   exact ab (show (K,x)∈A×ˢB from ⟨hK,inside hx⟩)
 have de:Continuous (fun K:R4=>K.det):=continuous_id.matrix_det
 have ti:Continuous (fun K:R4=>K 0 0):=(continuous_apply 0).comp (continuous_apply 0)
 filter_upwards [de.continuousAt.eventually (Iio_mem_nhds h.1),ti.continuousAt.eventually (Iio_mem_nhds h.2.1),pos] with K a b c
 exact ⟨a,b,c⟩

private theorem awayFromZero (G:R4)(h:good G)(u:Ix3→ℝ)(ne:u≠0):
 0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) u:=by
 let v:V:=WithLp.toLp 2 u
 have vn:v≠0:=by intro eq;apply ne;exact congrArg WithLp.ofLp eq
 let a:=‖v‖⁻¹
 have ap:0<a:=inv_pos.mpr (norm_pos_iff.mpr vn)
 have norm:‖a•v‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap]; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr vn)
 have positive:=h.2.2 (a•v) (by simpa only [mem_sphere,dist_zero_right] using norm)
 have price:spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) (a•v).ofLp =
   (a*a)*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) u:=by
   unfold spinPhysicalQuadratic
   simp only [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro i _
   apply Finset.sum_congr rfl;intro j _
   change _*(a*u i)*(a*u j) = (a*a)*(_*u i*u j)
   ring
 rw [price] at positive
 exact (mul_pos_iff_of_pos_left (mul_pos ap ap)).mp positive

/-- Vary s in the genuine *closed* interval, including both endpoints.
Positivity of the time covector and the complete four-coframe at every
signed point follow from the exact axis's own three-plane, not from a
Lorentz label inherited from a positive-wedge metric at a fictitious point. -/
theorem c30rTod6_the_actual_regular_parameter_family_has_a_common_open_temporal_Lorentz_room_with_true_four_coframes_from_its_own_axis_values_and_its_actual_closed_parameter_continuity
 (G:ℝ→Cov2)(U:Opens E)(p:E)(pu:p∈U)
 (cont:∀s:P,ContinuousAt (fun q:P×E=>G q.1.val q.2) (s,p))
 (sym:∀s∈P,∀z∈U,(G s z).transpose=G s z)
 (axis:∀s∈P,(G s p).det<0 ∧ G s p 0 0<0 ∧ ∀v:V,v∈sphere 0 1→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric (G s p)) v.ofLp):
 ∃O:Opens E,p∈O ∧ (O:Set E)⊆U ∧
 ∀s∈P,∀z∈O,(G s z).det<0 ∧ G s z 0 0<0 ∧ ((G s z)⁻¹) 0 0<0 ∧ (G s z).transpose=G s z ∧
 ∃J:E≃L[ℝ]E,∀u v,actualFillingPair4 (G s z) u v=graphMinkowskiPair (J u) (J v):=by
 let K:P×E→R4:=fun q=>G q.1.val q.2
 let Q:Set (P×E):=interior (K ⁻¹' {G:R4|good G})
 have footprint:(univ:Set P)×ˢ({p}:Set E)⊆Q:=by
   rintro ⟨s,z⟩ ⟨_,hp⟩
   have eq:z=p:=hp
   subst z
   exact mem_interior_iff_mem_nhds.mpr ((cont s).tendsto (oneNativeOpenGoodSet.mem_nhds (axis s s.property)))
 obtain ⟨A,V₀,_,vo,aa,inside,box⟩:=generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior footprint
 let O:Opens E:=⟨V₀∩(U:Set E),vo.inter U.isOpen⟩
 refine ⟨O,⟨inside (mem_singleton p),pu⟩,(fun _ h=>h.2),?_⟩
 intro s hs z hz
 let ss:P:=⟨s,hs⟩
 have q:(ss,z)∈Q:=box (show (ss,z)∈A×ˢV₀ from ⟨aa (mem_univ _),hz.1⟩)
 have hit:(ss,z)∈K ⁻¹' {h:R4|good h}:=interior_subset (s:=K ⁻¹' {h:R4|good h}) q
 have atz:good (G s z):=hit
 have symmetry:=sym s hs z hz.2
 have cof:=c30rTod6_a_true_symmetric_four_gram_with_positive_spatial_block_and_negative_determinant_owns_its_exact_negative_inverse_time_and_complete_Lorentz_coframe (G s z) symmetry atz.1 (awayFromZero _ atz)
 exact ⟨atz.1,atz.2.1,cof.1,symmetry,cof.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_regular_parameter_family_has_a_common_open_temporal_Lorentz_room_with_true_four_coframes_from_its_own_axis_values_and_its_actual_closed_parameter_continuity
