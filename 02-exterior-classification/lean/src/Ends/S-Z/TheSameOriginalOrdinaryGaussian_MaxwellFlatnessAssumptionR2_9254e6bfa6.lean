import C30RSeatEndsTheTrueDegenerateGaussianMetricAndItsOwnFaradayFieldHaveUniformLinearNearHorizonLimitsForAllTwelveNormalizedPhysicalComponentsAndEveryScaledWordAtAllMaterialTimesR4
import C30RSeatEndsTheSameActualPeriodicGaussianMetricAndMaxwellRowsPayAllNormalTimeOrdersOfEveryPhysicalErnstCovectorAndItsThreeOriginalPrimitivesR2
namespace EMClassification.C30RSeatEnds
open ClassificationInput Set Filter Function Topology Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryPrimitive Tod4 WedgeEdge
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "E" => SpaceTimeModel

/-- This is the original Einstein--Maxwell induction, not an extra decay assumption
on electric, magnetic, or gravitational potentials or a separately normalized frame. -/
theorem the_same_original_einstein_maxwell_gaussian_room_pays_every_real_time_flat_order_of_the_actual_signed_metric_matrix_and_all_sixteen_original_Faraday_slots
 (H:ClassificationInput (M:=M) (S:=S))(X:ℝ×(ℝ×(ℝ×ℝ))→M)(κ P s δ:ℝ)(O:Set (ℝ×ℝ))
 (physical:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ P s δ O)
 (all:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X κ δ O):
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 let W:=K⁻¹'(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let l:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let a:=fun z=>g z 3 3
 let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*l z) h₂ h₃ p q a
 EqOn G g W ∧ (∀z∈W,(G z).det<0) ∧ ∀n i j,gncActualTimeFlatOrder W n (fun z=>G z i j) ∧ gncActualTimeFlatOrder W n (fun z=>F z i j):=by
 intro K Y W g F f l h₂ h₃ p q a G
 let Z:=gncOriginalWrittenGNCComplexPair κ l h₂ h₃ p q a F
 obtain ⟨tube,norm,_⟩:=physical
 obtain ⟨wo,_,_,_,_,_,_,skew,lor,_⟩:=tube
 obtain ⟨_,_,_,repr,_⟩:=norm
 obtain ⟨_,jets⟩:=all
 have det(z:E)(hz:z∈W):(G z).det<0:=by rw [show G z=g z from repr hz];exact (lor z hz).1
 refine ⟨repr,det,?_⟩
 intro n
 let ft:=(gncActualTimeFlatOrder W n)
 have weak {u:E→ℝ} (h:gncActualTimeFlatOrder W (n+1) u):ft u:=gnc_actual_time_flat_weakens u W n (n+1) (Nat.le_succ _) h
 have radius:ft (axisRead 1):=by
   refine ⟨(axisRead 1).contDiff.contDiffOn,?_⟩
   have dr:gncActualTimePartial (axisRead 1)=(fun _=>0):=by
     funext z;change fderiv ℝ (axisRead 1) z (eAxis 0)=0
     rw [(axisRead 1).fderiv];simp [axisRead,eAxis]
   rw [dr];exact gnc_actual_real_sheet_zero_has_every_order W n
 have mul {u v:E→ℝ}(hu:ft u)(hv:ft v):ft (fun z=>u z*v z):=gnc_actual_time_flat_mul _ _ W wo n hu hv
 have add {u v:E→ℝ}(hu:ft u)(hv:ft v):ft (fun z=>u z+v z):=gnc_actual_time_flat_add _ _ W wo n hu hv
 have cst (b:ℝ):ft (fun _=>b):=gnc_actual_time_flat_const W n b
 have g00:=mul radius (add (cst (-2*κ)) (mul radius (jets n).f))
 have g02:=mul radius (weak (jets n).h₂F)
 have g03:=mul radius (weak (jets n).h₃F)
 have pF:=weak (jets n).pF;have qF:=weak (jets n).qF;have aF:=weak (jets n).sF
 have mat(i j:Ix4):ft (fun z=>G z i j):=by
   fin_cases i <;> fin_cases j <;> first | exact g00 | exact g02 | exact g03 | exact pF | exact qF | exact aF | exact cst 1 | exact cst 0
 have realpart (i j:Ix4)(m:ℕ)(h:gncActualComplexTimeFlatOrder W m (fun z=>Z z i j)):
     gncActualTimeFlatOrder W m (fun z=>F z i j):=by
   simpa only [Z,gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
     Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using h.1
 have F01:=weak (realpart 0 1 _ (jets n).E)
 have F02:=weak (realpart 0 2 _ ((jets n).X 0));have F03:=weak (realpart 0 3 _ ((jets n).X 1))
 have F12:=realpart 1 2 _ ((jets n).J 0);have F13:=realpart 1 3 _ ((jets n).J 1)
 have F23:=weak (realpart 2 3 _ ((jets n).B 0 1))
 have flip (i j:Ix4)(z:E):F z j i= -F z i j:=congrFun (congrFun (skew z) i) j
 have diag(i:Ix4):ft (fun z=>F z i i):=by
   have eq:(fun z=>F z i i)=(fun _=>0):=by funext z;linarith only [flip i i z]
   rw [eq];exact cst 0
 have rev {i j:Ix4}(h:ft (fun z=>F z i j)):ft (fun z=>F z j i):=by
   have eq:(fun z=>F z j i)=(fun z=>0-F z i j):=by funext z;simpa only [zero_sub] using flip i j z
   rw [eq];exact gnc_actual_time_flat_sub _ _ W wo n (cst 0) h
 intro i j
 refine ⟨mat i j,?_⟩
 fin_cases i <;> fin_cases j <;> first | exact diag _ | exact F01 | exact F02 | exact F03 | exact F12 | exact F13 | exact F23 | exact rev F01 | exact rev F02 | exact rev F03 | exact rev F12 | exact rev F13 | exact rev F23
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_einstein_maxwell_gaussian_room_pays_every_real_time_flat_order_of_the_actual_signed_metric_matrix_and_all_sixteen_original_Faraday_slots
