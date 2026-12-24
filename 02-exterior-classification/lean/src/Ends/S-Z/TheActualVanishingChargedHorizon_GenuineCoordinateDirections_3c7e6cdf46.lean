import C30RSeatEndsVanishingOfTheSymmetricDerivativeOfTheSameRaisedAngularDriftIsExactlyWhatPreservesItsOriginalPhysicalInverseMetricDensityR4
open Set Function Filter Matrix
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "D" => originalNHNativeAngularDerivative

/-- In the real zero-section coordinates the covariant screen is a Killing
tensor for the genuine raised material velocity, in precisely the ordinary
three-slot form seen by differentiating its original chart flow. -/
theorem the_vanishing_shear_on_the_original_charged_horizon_makes_its_own_native_velocity_satisfy_every_covariant_metric_Killing_row
 {O:Set E}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(x:E)(hx:x∈O)
 (w:Fin 2→E→ℝ)(wd:∀i,DifferentiableAt ℝ (w i) x)
 (zero:∀i j,originalNHNativeSymmetricDerivative A w i j x=0):
 let G:=fun i j (z:E)=>actualNHScreenCov A.a A.b A.c z i j
 let V:=originalNHNativeRaised A w
 ∀ i j, (∑k:Fin 2,V k x*D k (G i j) x)
   +(∑k:Fin 2,G k j x*D i (V k) x)+(∑k:Fin 2,G i k x*D j (V k) x)=0:=by
 intro G V
 let h:=fun i j=>actualNHScreenInverse A.a A.b A.c x i j
 let C:=fun k i j=>actualNHScreenChristoffel A.a A.b A.c x k i j
 let d:=originalNHNativeCovectorDerivative A w
 have inv(i j:Fin 2):(∑k:Fin 2,G i k x*h k j)=(if i=j then 1 else 0):=by
   have δ:gncScreenDet (A.a x) (A.b x) (A.c x)≠0:=(A.positive x hx).ne'
   fin_cases i <;> fin_cases j <;> simp [G,h,actualNHScreenCov,actualNHScreenInverse,Fin.sum_univ_two] <;> field_simp [δ] <;> unfold gncScreenDet <;> ring
 have sy(i j:Fin 2):G i j x=G j i x:=by fin_cases i <;>fin_cases j <;>rfl
 have cs(k i j:Fin 2):C k i j=C k j i:=congrFun (the_actual_horizon_screen_connection_has_zero_torsion_on_its_own_two_original_direction_labels A k i j) x
 obtain ⟨_,dv,_⟩:=the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx w wd
 have raise(a k:Fin 2):D a (V k) x=(∑m:Fin 2,h k m*d a m x)-(∑m:Fin 2,C k a m*V m x):=dv a k
 have lower(a j:Fin 2):(∑k:Fin 2,G j k x*D a (V k) x)=d a j x-(∑m:Fin 2,(∑k:Fin 2,G j k x*C k a m)*V m x):=by
   calc
    _=(∑m:Fin 2,(∑k:Fin 2,G j k x*h k m)*d a m x)-(∑m:Fin 2,(∑k:Fin 2,G j k x*C k a m)*V m x):=by simp only [raise,Fin.sum_univ_two];ring
    _=_:=by simp [inv]
 have parallel(k i j:Fin 2):D k (G i j) x=∑m:Fin 2,(G m j x*C m k i+G i m x*C m k j):=the_original_charged_screen_metric_is_parallel_in_its_own_material_angular_coordinates A x hx k i j
 intro i j
 have swap:(∑k:Fin 2,G k j x*D i (V k) x)=∑k:Fin 2,G j k x*D i (V k) x:=by
   apply Finset.sum_congr rfl;intro k _;rw [sy k j]
 have cancel(k:Fin 2):D k (G i j) x=(∑m:Fin 2,G j m x*C m i k)+(∑m:Fin 2,G i m x*C m j k):=by
   rw [parallel,Finset.sum_add_distrib]
   congr 1
   · apply Finset.sum_congr rfl;intro m _;rw [sy m j,cs m k i]
   · apply Finset.sum_congr rfl;intro m _;rw [cs m k j]
 have skew:=zero i j
 change (d i j x+d j i x)/2=0 at skew
 rw [swap,lower,lower]
 simp only [cancel,Fin.sum_univ_two]
 linarith only [skew]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_vanishing_shear_on_the_original_charged_horizon_makes_its_own_native_velocity_satisfy_every_covariant_metric_Killing_row
