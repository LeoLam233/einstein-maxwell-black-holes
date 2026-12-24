import C30RSeatEndsTheSameOriginalOrdinaryAndMixedPositiveGravityRimsHaveAGenuineCommonFiniteAngularCoverAndUniformAbsoluteNegativeClockDualForTheWholeCanonicalSharpFamilyR2
import C30RSeatEndsTheActualPositiveGravityStationaryTimeHasItsLiteralLogRatioGermOnTheUnequalOrdinaryAxesAndOnBothTypesOfTheTrueMixedPositiveSquare
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][CompactSpace C]


/-- The estimate concerns the differential of this chosen physical time itself.
It is read at the very same material zero-time event; no second system of
Rindler charts or canonical potentials is supplied. -/
def OriginalTrueSharpTerminalClockTube
 (θ:∀i:C,OpenPartialHomeomorph C Ω)(X:C→E→M)(O:C→Set E)
 (Q:ℝ→(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ)(time:M→ℝ)(event:ℝ→C→M)(μ ν:ℝ):Prop:=
 ∃(N:Finset C)(V:C→Set C)(d m:ℝ),0<d∧0<m∧(∀i,IsOpen (V i)∧i∈V i∧V i⊆(θ i).source)∧
 (∀y,∃i∈N,y∈V i)∧∀i∈N,∀y∈V i,∀r∈Ioo (0:ℝ) d,
 let z:=c30rTod5LiftArmScreen (θ i y)+r • (μ • eAxis 0+ν • eAxis 1)
 z∈O i ∧ X i z=event r y ∧ ∀s∈Icc (0:ℝ) 1,
 let G:=restMassActualNativeSpacetimeTensorPull (X i) (Q s) z
 G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial (time∘X i) z) ≤ -m/r^2

private theorem original_clock_and_event_on_an_actual_finite_rim
 (θ:∀i:C,OpenPartialHomeomorph C Ω)(X:C→E→M)(O:C→Set E)(Q:ℝ→(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ)
 (κ μ ν d₀:ℝ)(time:M→ℝ)(event:ℝ→C→M)(h₀:0<d₀)(pre:OriginalSharpNondegeneratePhysicalClockTube θ X O Q κ μ ν)
 (real:∀i y,y∈(θ i).source→∀r∈Ioo (0:ℝ) d₀,
 let z:=c30rTod5LiftArmScreen (θ i y)+r • (μ • eAxis 0+ν • eAxis 1)
 z∈O i→X i z=event r y ∧ ∃(σ c:ℝ),σ^2=1 ∧ time∘X i=ᶠ[𝓝 z]fun w=>c+σ/(2*κ)*(Real.log (w 0)-Real.log (w 1))):
 OriginalTrueSharpTerminalClockTube θ X O Q time event μ ν:=by
 obtain ⟨N,V,d,m,dp,mp,openV,covers,unit⟩:=pre
 refine ⟨N,V,min d d₀,m,lt_min dp h₀,mp,openV,covers,?_⟩
 intro i hi y hy r hr z
 have raw:=unit i hi y hy r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
 obtain ⟨event',σ,c,sign,clock⟩:=real i y ((openV i).2.2 hy) r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_right _ _)⟩ raw.1
 refine ⟨raw.1,event',?_⟩
 intro s hs
 exact ⟨(raw.2 s hs).1,(raw.2 s hs).2 _ σ c sign clock⟩

theorem the_actual_log_clock_of_this_mixed_material_terminal_has_one_negative_canonical_dual_square_on_its_own_exact_physical_diagonal_at_all_angles_and_all_sharp_parameters
 [TopologicalSpace K][CompactSpace K]{H:ClassificationInput (M:=M) (S:=S)}
 (Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×K→M}{κ η:ℝ}(kp:0<κ)(ep:0<η)(A:∀i:K,OriginalCountedPhysicalRindlerPatch H Y κ i)
 (B:∀i,OriginalCountedSignedSharpRindlerRoom Qe adm (A i))
 (mark:C→K)(onto:Surjective mark)(X:ℝ→ℝ→C→M)(time:M→ℝ)
 (same:∀u v,(u,v)∈truePositiveNormalSquare η→∀y,X u v y=Y ((u,v),mark y))
 (clock:∀u v,0<u→0<v→Real.sqrt (u*v)<η→∀y,time (X u v y)=(Real.log u-Real.log v)/(2*κ)):
 OriginalTrueSharpTerminalClockTube (fun i=>(A i).θ) (fun i=>(A i).X) (fun i=>((B i).O:Set E)) (c30rGlobalSharpTensor Qe) time (fun r y=>Y ((r,r),y)) 1 1:=by
 apply original_clock_and_event_on_an_actual_finite_rim _ _ _ _ κ 1 1 η time _ ep (each_actual_mixed_positive_rim_pays_the_uniform_negative_canonical_inverse_of_its_original_log_clock_on_its_whole_small_physical_angular_tube Qe adm kp A B 1 1 one_pos one_pos)
 intro i y ys r hr z oz
 have za:z 0=r:=by simp [z,c30rTod5LiftArmScreen,eAxis]
 have zb:z 1=r:=by simp [z,c30rTod5LiftArmScreen,eAxis]
 have ang:(z 2,z 3)=(A i).θ y:=by ext <;>simp [z,c30rTod5LiftArmScreen,eAxis]
 have oz':z∈(A i).O:=(B i).domain oz
 have id:=((A i).positive_room z oz' (za ▸ hr.1) (zb ▸ hr.1)).2.2.1
 rw [ang,(A i).θ.left_inv ys,za,zb] at id
 exact ⟨id,1,0,by norm_num,the_actual_wholly_or_partly_attained_two_normal_writer_reads_its_own_material_clock_as_the_log_ratio_on_the_same_open_physical_quadrant H Y X mark onto κ η ep time same clock (A i) z oz' (za ▸ hr) (zb ▸ hr)⟩

theorem the_actual_registered_positive_ordinary_time_has_one_negative_canonical_dual_square_on_its_exact_unequal_axis_zero_cut_for_every_angle_and_parameter
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]{H:ClassificationInput (M:=M) (S:=S)}
 (Qe:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}(kp:0<κ)(A:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)
 (B:∀i,OriginalCountedSignedSharpOrdinaryRoom Qe adm (A i))(up:Bool)(time:M→ℝ)(w:ℝ)(wp:0<w)
 (clock:∀r∈Ioo (0:ℝ) w,∀s y,time (J r (s,y))=orientedStationaryTime up (s-(2*κ)⁻¹*Real.log r)):
 let μ:=Real.sqrt (κ/2)
 OriginalTrueSharpTerminalClockTube (chartAt Ω) (actualArmSpacetimeRead J κ) (fun i=>((B i).O:Set E)) (c30rGlobalSharpTensor Qe) time
   (fun r y=>J ((κ/2)*r^2) (-((2*(-Real.log r)-Real.log (κ/2))/(2*κ)),y)) μ μ⁻¹:=by
 intro μ
 have mp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
 let b:=Real.sqrt (2*w/κ)
 have bpos:0<b:=Real.sqrt_pos.mpr (by positivity)
 have b2:b^2=2*w/κ:=Real.sq_sqrt (by positivity)
 apply original_clock_and_event_on_an_actual_finite_rim _ _ _ _ κ μ μ⁻¹ b time _ bpos (each_original_positive_gravity_gaussian_arm_pays_the_uniform_negative_sharp_clock_inverse_on_its_true_unequal_axis_ratio_tube Qe adm kp A B μ μ⁻¹ mp (inv_pos.mpr mp))
 intro i y ys r hr z oz
 have er:Real.exp (-(-Real.log r))=r:=by simp [Real.exp_log hr.1]
 obtain ⟨az,bz,event⟩:=the_positive_ordinary_terminal_clock_has_its_exact_source_point_at_the_fixed_square_root_ratio_in_every_actual_gaussian_arm J κ kp i y ys (-Real.log r)
 rw [er] at az bz event
 have za:z 0=μ*r:=by simp [z,c30rTod5LiftArmScreen,eAxis,mul_comm]
 have zb:z 1=μ⁻¹*r:=by simp [z,c30rTod5LiftArmScreen,eAxis,mul_comm]
 have zz:κ*z 0*z 1/2=κ*r^2/2:=by rw [za,zb];field_simp [mp.ne'] <;> ring
 have r2:r^2<b^2:=sq_lt_sq' (by linarith [hr.1]) hr.2
 rw [b2] at r2
 have rad:κ*z 0*z 1/2<w:=by rw [zz];have c:=(lt_div_iff₀ kp).mp r2;nlinarith
 obtain ⟨sign,read⟩:=the_clock_of_the_same_counted_ordinary_positive_gaussian_arm_really_is_the_log_ratio_in_its_native_signed_coordinates_up_to_one_fixed_affine_constant up κ kp J time w clock i z (za ▸ mul_pos mp hr.1) (zb ▸ mul_pos (inv_pos.mpr mp) hr.1) rad
 exact ⟨event,_,_,sign,read⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_log_clock_of_this_mixed_material_terminal_has_one_negative_canonical_dual_square_on_its_own_exact_physical_diagonal_at_all_angles_and_all_sharp_parameters
#print axioms EMClassification.C30RSeatEnds.the_actual_registered_positive_ordinary_time_has_one_negative_canonical_dual_square_on_its_exact_unequal_axis_zero_cut_for_every_angle_and_parameter
