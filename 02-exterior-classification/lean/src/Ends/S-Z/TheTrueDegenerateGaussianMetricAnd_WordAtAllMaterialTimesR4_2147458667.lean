import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius
import C30RSeatEndsThePhysicalInverseRadialSlotOfANormalizedGaussianOrdinaryEndIsTwoKappaTimesItsOwnRadiusWithUniformQuadraticRemainderForEveryMaterialTimeAndNegativeGravityWouldMakeItTimelikeR3
import TOD2_CORNER_GNC_ACTUAL_RADIAL_EINSTEIN_KILLS_SHIFT_WORD_R5
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_FACTOR_R6
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- Division by the actual signed radius costs exactly one Taylor order.
This is the vA Maxwell row: use its vanishing on the whole real sheet,
not merely vanishing at a single chosen time. -/
private theorem true_flat_radial_division
    (W:Set SpaceTimeModel)(wo:IsOpen W)(m:SpaceTimeModel→ℝ)
    (ms:ContDiffOn ℝ ∞ m W)(flat:∀n:ℕ,gncActualTimeFlatOrder W n m)
    (vanish:∀x∈W,axisRead 1 x=0→m x=0)
    (seg:∀x∈W,MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) W):
    let f:=gncActualNormalizedRadialQuotient m
    EqOn m (fun z=>axisRead 1 z*f z) W ∧ ∀n:ℕ,gncActualTimeFlatOrder W n f:=by
  intro f
  have fs:ContDiffOn ℝ ∞ f W:=gnc_actual_normalized_radial_quotient_smooth_in_same_room m W W wo wo ms seg
  have equal:EqOn m (fun z=>axisRead 1 z*f z) W:=fun x hx=>
    gnc_actual_same_sheet_vanishing_gives_radial_factor m W wo (ms.of_le (by simp)) vanish x (seg x hx)
  refine ⟨equal,fun n=>⟨fs,?_⟩⟩
  let g:=gncActualTimePartial f
  have gs:ContDiffOn ℝ ∞ g W:=gnc_actual_smooth_partial_on_open f W wo fs 0
  have eg:EqOn (fun z=>axisRead 1 z*g z) (gncActualTimePartial (fun z=>axisRead 1 z*f z)) W:=by
    intro z hz
    exact (gnc_actual_first_time_partial_of_r_factor f z ((fs.contDiffAt (wo.mem_nhds hz)).differentiableAt (by simp))).symm
  have orig:=gnc_actual_time_flat_congr_open W wo (n+1) (fun z=>axisRead 1 z*f z) m equal.symm (flat (n+1))
  have doubled:=gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ W wo eg (n+1) orig.2
  intro z hz zr k hk
  have eq:=doubled z hz zr (k+1) (by omega)
  rw [gnc_actual_sheet_radial_position_raises_word_one g W wo gs k z hz zr] at eq
  exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)

def ActualTrueNearHorizonWordPrice (W:Set SpaceTimeModel)(f:SpaceTimeModel→ℝ):Prop:=
  ∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) 1,∀z∈W,
    |gncActualOrdinaryWord I (f∘actualNHDilation ε) z-
      gncActualOrdinaryWord I (f∘actualNHReferenceRadialScaleCL 0) z|≤B*ε

/-- These are all six independent normalized metric rows and all six
independent normalized Faraday rows. The vA rows are divided by the
*true* Gaussian r, before the inverse-time velocity of the dilation
is applied. Every fixed derivative order is uniform for all v. -/
theorem the_genuine_zero_gravity_Einstein_Maxwell_Gaussian_arm_itself_has_its_uniform_linear_limit_for_every_scaled_word_of_all_twelve_actual_metric_and_Faraday_coefficients
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)
 (P a δ:ℝ)(pp:0<P)(dp:0<δ)(O:Set (ℝ×ℝ))(oo:IsOpen O)(b:ℝ×ℝ)(bo:b∈O)
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X 0 P a δ O)
 (all:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X 0 δ O):
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 let W:=K ⁻¹' (Ioo (-δ) δ ×ˢ((univ:Set ℝ)×ˢO))
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let ell:=gncActualNormalizedRadialQuotient (fun z=>f z+2*0)
 let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
 let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
 let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
 let R:=fun (i j:Ix4)(z:SpaceTimeModel)=>F z i j
 let X₂:=gncActualNormalizedRadialQuotient (R 0 2);let X₃:=gncActualNormalizedRadialQuotient (R 0 3)
 EqOn (gncActualRadialMetric (fun z=>axisRead 1 z*ell z) h₂ h₃ p q s) g W ∧
 (∀z∈W,R 0 2 z=axisRead 1 z*X₂ z ∧ R 0 3 z=axisRead 1 z*X₃ z) ∧
 ∃w>0,∃d>0,Metric.closedBall b d⊆O ∧
   let W':=K ⁻¹' (Ioo (-w) w×ˢ((univ:Set ℝ)×ˢMetric.ball b d))
   ∀ξ:SpaceTimeModel→ℝ,(ξ=ell ∨ ξ=h₂ ∨ ξ=h₃ ∨ ξ=p ∨ ξ=q ∨ ξ=s ∨ ξ=R 0 1 ∨ ξ=X₂ ∨ ξ=X₃ ∨ ξ=R 1 2 ∨ ξ=R 1 3 ∨ ξ=R 2 3)→
     ActualTrueNearHorizonWordPrice W' ξ:=by
 intro K Y W g F f ell h₂ h₃ p q s R X₂ X₃
 let Z:=gncOriginalWrittenGNCComplexPair 0 ell h₂ h₃ p q s F
 obtain ⟨tube,norm,_,edge,_⟩:=field
 obtain ⟨wo,seg,time,_,_,fs,_,_,_,period⟩:=tube
 obtain ⟨_,_,_,repr,_,shift⟩:=norm
 obtain ⟨_,jets⟩:=all
 have weak {u:SpaceTimeModel→ℝ} {n:ℕ} (h:gncActualTimeFlatOrder W (n+1) u):gncActualTimeFlatOrder W n u:=gnc_actual_time_flat_weakens u W n (n+1) (Nat.le_succ _) h
 have realpart(i j:Ix4)(n:ℕ)(jet:gncActualComplexTimeFlatOrder W n (fun z=>Z z i j)):
     gncActualTimeFlatOrder W n (R i j):=by
   simpa only [Z,R,gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using jet.1
 have mj(i j:Ix4):∀z∈W,g (z+P • eAxis 0) i j=g z i j:=fun z hz=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (period z hz).1
 have ej(i j:Ix4):∀z∈W,R i j (z+P • eAxis 0)=R i j z:=fun z hz=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (period z hz).2
 have zero(z)(hz:z∈W)(zr:axisRead 1 z=0)(k:Fin 2):F z 0 (gncOriginalScreenAxis k)=0:=by
   have h:=congrArg Complex.re ((edge z hz zr).1 k)
   simpa only [gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.zero_re] using h
 obtain ⟨a₂,f₂⟩:=true_flat_radial_division W wo (R 0 2) (fs 0 2) (fun n=>weak (realpart 0 2 _ ((jets n).X 0))) (fun z hz zr=>zero z hz zr 0) seg
 obtain ⟨a₃,f₃⟩:=true_flat_radial_division W wo (R 0 3) (fs 0 3) (fun n=>weak (realpart 0 3 _ ((jets n).X 1))) (fun z hz zr=>zero z hz zr 1) seg
 have perm(j:Ix4):∀z∈W,gncActualNormalizedRadialQuotient (R 0 j) (z+P • eAxis 0)=gncActualNormalizedRadialQuotient (R 0 j) z:=
   gnc_actual_same_radial_factor_is_periodic (R 0 j) W wo (fs 0 j) P (fun z hz=>time z hz P) (ej 0 j) seg
 obtain ⟨w,wp,d,dd,within,_,words⟩:=the_actual_signed_material_Gaussian_end_itself_has_one_smaller_angular_disk_with_uniform_periodic_bounds_and_linear_near_horizon_convergence_of_every_native_word_at_all_real_times δ P dp pp O oo b bo
 refine ⟨?_,fun z hz=>⟨a₂ hz,a₃ hz⟩,w,wp,d,dd,within,?_⟩
 · change EqOn (gncActualRadialMetric (fun z=> -2*(0:ℝ)+axisRead 1 z*ell z) h₂ h₃ p q s) g W at repr
   simpa only [mul_zero,zero_add] using repr
 · intro small ξ hx
   change ξ=ell ∨ ξ=h₂ ∨ ξ=h₃ ∨ ξ=p ∨ ξ=q ∨ ξ=s ∨ ξ=R 0 1 ∨ ξ=X₂ ∨ ξ=X₃ ∨ ξ=R 1 2 ∨ ξ=R 1 3 ∨ ξ=R 2 3 at hx
   let W':=K ⁻¹' (Ioo (-w) w×ˢ((univ:Set ℝ)×ˢMetric.ball b d))
   have go (v:SpaceTimeModel→ℝ)(flat:∀n:ℕ,gncActualTimeFlatOrder W n v)(period:∀z∈W,v (z+P • eAxis 0)=v z):ActualTrueNearHorizonWordPrice W' v:=
     words v (flat 0).1 period flat
   rcases hx with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
   · exact go ell (fun n=>(jets n).f) (fun z hz=>(shift z hz).1)
   · exact go h₂ (fun n=>weak (jets n).h₂F) (fun z hz=>(shift z hz).2.1)
   · exact go h₃ (fun n=>weak (jets n).h₃F) (fun z hz=>(shift z hz).2.2)
   · exact go p (fun n=>weak (jets n).pF) (mj 2 2)
   · exact go q (fun n=>weak (jets n).qF) (mj 2 3)
   · exact go s (fun n=>weak (jets n).sF) (mj 3 3)
   · exact go (R 0 1) (fun n=>weak (realpart 0 1 _ (jets n).E)) (ej 0 1)
   · exact go X₂ f₂ (perm 2)
   · exact go X₃ f₃ (perm 3)
   · exact go (R 1 2) (fun n=>realpart 1 2 _ ((jets n).J 0)) (ej 1 2)
   · exact go (R 1 3) (fun n=>realpart 1 3 _ ((jets n).J 1)) (ej 1 3)
   · exact go (R 2 3) (fun n=>weak (realpart 2 3 _ ((jets n).B 0 1))) (ej 2 3)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_zero_gravity_Einstein_Maxwell_Gaussian_arm_itself_has_its_uniform_linear_limit_for_every_scaled_word_of_all_twelve_actual_metric_and_Faraday_coefficients
