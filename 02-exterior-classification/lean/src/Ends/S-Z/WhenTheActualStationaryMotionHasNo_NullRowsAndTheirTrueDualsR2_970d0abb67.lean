import C30RSeatEndsTheSameActualPeriodicGaussianMetricAndMaxwellRowsPayAllNormalTimeOrdersOfEveryPhysicalErnstCovectorAndItsThreeOriginalPrimitivesR2
import TOD2_CORNER_GNC_ACTUAL_NULL_SCREEN_NATIVE_HODGE_R3
import TOD2_CORNER_GNC_ACTUAL_SHEET_NONAFFINITY_R5
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance OriginalPotentialJets
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- No orthonormal chart or value of the dual is prescribed.  The zero
pullback and its original Hodge star are computed in the same null frame. -/
theorem a_normal_to_the_original_gaussian_horizon_with_no_stationary_screen_velocity_pays_both_tangential_components_of_the_same_corrected_twist_and_Maxwell_differentials
 (x:E)(zero:axisRead 1 x=0)(f h k p q a:E→ℝ)
 (ds:DifferentiableAt ℝ f x)(dh:DifferentiableAt ℝ h x)(dk:DifferentiableAt ℝ k x)
 (screen:0<gncScreenDet (p x) (q x) (a x))(F:Cov2)(anti:∀i j,F x j i= -F x i j)
 (f₂:F x 0 2=0)(f₃:F x 0 3=0)(σ v A B:ℝ):
 let G:=gncActualRadialMetric f h k p q a
 let T:E→E:=fun _=>v • eAxis 0
 let K:=writtenKillingTwo G T
 let c:=fun (Z:Cov2)(j:Ix4)=>chartB Z x (T x) (eAxis j)
 (K x 0 2=0 ∧ K x 0 3=0) ∧ ∀j:Ix4,j=2 ∨ j=3→
  c F j=0 ∧ c (writtenFixedHodge G F σ) j=0 ∧
    c (writtenFixedHodge G K σ) j-2*(A*c (writtenFixedHodge G F σ) j-B*c F j)=0:=by
 intro G T K c
 have sl(Z:Cov2)(z:E)(j:Ix4):chartB Z z (T z) (eAxis j)=v*Z z 0 j:=by
   calc
     _=contractTwo (fun t a=>T t a) Z z j:=actual_native_the_original_written_Killing_covector_reads_the_same_four_lowered_slots Z T z j
     _=v*Z z 0 j:=by simp [T,contractTwo,Fin.sum_univ_four,eAxis]
 have row(j:Ix4):(fun z:E=>writtenKillingOne G T z j)=(fun z:E=>v*G z 0 j):=funext (fun z=>sl G z j)
 have er (l:E→ℝ)(hd:DifferentiableAt ℝ l x)(i:Ix4)(ne:i≠1):
    chartPartial (fun z=>v*(axisRead 1 z*l z)) x i=0:=by
   have id:(fun z=>v*(axisRead 1 z*l z))=(fun z=>axisRead 1 z*(v*l z)):=funext (fun z=>by ring)
   rw [id,gnc_actual_radial_factor_first _ x zero (hd.const_mul v) i]
   simp [ne]
 have kk₂:K x 0 2=0:=by
   change chartPartial _ x 0-chartPartial _ x 2=0
   rw [row 2,row 0]
   change chartPartial (fun z=>v*(axisRead 1 z*h z)) x 0-chartPartial (fun z=>v*(axisRead 1 z*f z)) x 2=0
   rw [er h dh 0 (by decide),er f ds 2 (by decide),sub_zero]
 have kk₃:K x 0 3=0:=by
   change chartPartial _ x 0-chartPartial _ x 3=0
   rw [row 3,row 0]
   change chartPartial (fun z=>v*(axisRead 1 z*k z)) x 0-chartPartial (fun z=>v*(axisRead 1 z*f z)) x 3=0
   rw [er k dk 0 (by decide),er f ds 3 (by decide),sub_zero]
 have basis:G x=gncMetricMat 0 0 0 (p x) (q x) (a x):=by
   change gncMetricMat (axisRead 1 x*f x) (axisRead 1 x*h x) (axisRead 1 x*k x) _ _ _=_
   rw [zero,zero_mul,zero_mul,zero_mul]
 have star(Z:Cov2)(az:∀i j,Z x j i= -Z x i j)(u:Z x 0 2=0)(w:Z x 0 3=0):
    writtenFixedHodge G Z σ x 0 2=0 ∧ writtenFixedHodge G Z σ x 0 3=0:=by
   have st:=gnc_actual_written_null_physical_Hodge_reads_screen (p x) (q x) (a x) screen (Z x) az
   have s₂:writtenFixedHodge G Z 1 x 0 2=0:=by
     rw [writtenFixedHodge_eq_physical,basis,st.2.2.1]
     simp [gncNullCutStar,u,w]
   have s₃:writtenFixedHodge G Z 1 x 0 3=0:=by
     rw [writtenFixedHodge_eq_physical,basis,st.2.2.2.1]
     simp [gncNullCutStar,u,w]
   change 1*hodgeTwo G Z x 0 2=0 at s₂
   change 1*hodgeTwo G Z x 0 3=0 at s₃
   rw [one_mul] at s₂ s₃
   change σ*hodgeTwo G Z x 0 2=0 ∧ σ*hodgeTwo G Z x 0 3=0
   rw [s₂,s₃,mul_zero];exact ⟨rfl,rfl⟩
 have ksk(i j:Ix4):K x j i= -K x i j:=by unfold K writtenKillingTwo dOne;ring
 have stF:=star F anti f₂ f₃
 have stK:=star K ksk kk₂ kk₃
 refine ⟨⟨kk₂,kk₃⟩,?_⟩
 intro j hj
 rcases hj with rfl|rfl <;> dsimp only [c] <;> simp only [sl,f₂,f₃,stF.1,stF.2,stK.1,stK.2,mul_zero,sub_zero,and_self]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_normal_to_the_original_gaussian_horizon_with_no_stationary_screen_velocity_pays_both_tangential_components_of_the_same_corrected_twist_and_Maxwell_differentials
