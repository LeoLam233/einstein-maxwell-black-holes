import C30RSeatEndsTheSameActualHorizontalSharpMetricOnEveryPhysicalAnnulusEvaluatesOneSmoothEightReadingFunctionOfItsOriginalMetricStationaryCovectorAndThreeTrueErnstFieldsThroughoutTheClosedParameterIntervalR3
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Filter Topology Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "E₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


abbrev OriginalSharpSpacetimeReadingIndex:=Option ((Ix4×Ix4)⊕(Ix4⊕Fin 3))
local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)

def originalSharpSpacetimeReadingBook (s:ℝ)(G:FourMatrix)(v:E)(e b ψ:ℝ):Book
 | none=>s
 | some (.inl ij)=>G ij.1 ij.2
 | some (.inr (.inl i))=>v i
 | some (.inr (.inr i))=>![e,b,ψ] i

def originalSharpSpacetimeBookStationaryRow (p:Book)(j:Ix4):ℝ:=
 ∑i:Ix4,p (some (.inr (.inl i)))*p (some (.inl (i,j)))
def originalSharpSpacetimeBookStationaryNorm (p:Book):ℝ:=
 -(∑j:Ix4,p (some (.inr (.inl j)))*originalSharpSpacetimeBookStationaryRow p j)
def originalSharpSpacetimeBookEight (i j:Ix4)(p:Book):E₈:=
 ![p none,originalSharpSpacetimeBookStationaryNorm p,p (some (.inr (.inr 0))),p (some (.inr (.inr 1))),
 p (some (.inr (.inr 2))),p (some (.inl (i,j))),originalSharpSpacetimeBookStationaryRow p i,originalSharpSpacetimeBookStationaryRow p j]

theorem the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots (i j:Ix4):
 ContDiff ℝ ∞ originalSharpSpacetimeBookStationaryNorm ∧
 ContDiff ℝ ∞ (originalSharpSpacetimeBookEight i j):=by
 have row(k:Ix4):ContDiff ℝ ∞ (fun p=>originalSharpSpacetimeBookStationaryRow p k):=by
   unfold originalSharpSpacetimeBookStationaryRow;fun_prop
 have n:ContDiff ℝ ∞ originalSharpSpacetimeBookStationaryNorm:=by
   unfold originalSharpSpacetimeBookStationaryNorm;fun_prop (disch:=assumption)
 refine ⟨n,contDiff_pi.mpr ?_⟩
 intro k
 fin_cases k
 · change ContDiff ℝ ∞ (fun p:Book=>p none);fun_prop
 · exact n
 · change ContDiff ℝ ∞ (fun p:Book=>p (some (.inr (.inr 0))));fun_prop
 · change ContDiff ℝ ∞ (fun p:Book=>p (some (.inr (.inr 1))));fun_prop
 · change ContDiff ℝ ∞ (fun p:Book=>p (some (.inr (.inr 2))));fun_prop
 · change ContDiff ℝ ∞ (fun p:Book=>p (some (.inl (i,j))));fun_prop
 · exact row i
 · exact row j

theorem the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)(z:E)(v:E)
 (trueT:mfderiv STModel STModel X z v=H.T (X z))(s:ℝ)(i j:Ix4):
 let g:=restMassActualNativeSpacetimeTensorPull X H.g
 let p:=originalSharpSpacetimeReadingBook s (g z) v (Q.a (X z)) (Q.b (X z)) (Q.ψ (X z))
 originalSharpSpacetimeBookStationaryNorm p=c30rOriginalF H (X z) ∧
 restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z i j=actualSharpEightValue (originalSharpSpacetimeBookEight i j p):=by
 intro g p
 let L:=mfderiv STModel STModel X z
 let G:=H.g (X z)
 let T:=H.T (X z)
 have rep: (∑k:Ix4,v k • L (eAxis k))=L v:=calc
   _ = L (∑k:Ix4,v k • eAxis k):=by
      let v' : Ix4 → TangentSpace STModel z := fun k => v k • eAxis k
      have h := map_sum L.toLinearMap v' Finset.univ
      change ∑ k, v k • L (eAxis k) = L (∑ k, v' k)
      change L (∑ k, v' k) = ∑ k, L (v' k) at h
      rw [h]
      apply Finset.sum_congr rfl;intro k _
      exact (L.toLinearMap.map_smul (v k) (eAxis k)).symm
   _ = L v:=congrArg L (sum_smul_eAxis v)
 have cov(k:Ix4):G T (L (eAxis k))=originalSharpSpacetimeBookStationaryRow p k:=by
   change G T _=∑j:Ix4,v j*g z j k
   rw [show T=L v from trueT.symm,←rep]
   simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul];rfl
 have norm: G T T= -originalSharpSpacetimeBookStationaryNorm p:=calc
   G T T=G T (∑k:Ix4,v k • L (eAxis k)):=by rw [rep,trueT]
   _=∑k:Ix4,v k*originalSharpSpacetimeBookStationaryRow p k:=by simp only [map_sum,map_smul,smul_eq_mul,cov]
   _=_:=by simp [originalSharpSpacetimeBookStationaryNorm,p,originalSharpSpacetimeReadingBook]
 refine ⟨by change originalSharpSpacetimeBookStationaryNorm p= -(G T T);rw [norm,neg_neg],?_⟩
 have h:=every_true_horizontal_sharp_spacetime_slot_is_the_same_smooth_eight_variable_physical_function Q X z i j s
 change restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) z i j=
   actualSharpEightValue ![s,-(G T T),Q.a (X z),Q.b (X z),Q.ψ (X z),g z i j,G T (L (eAxis i)),G T (L (eAxis j))] at h
 rw [norm,neg_neg,cov,cov] at h
 exact h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots
#print axioms EMClassification.C30RSeatEnds.the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame
