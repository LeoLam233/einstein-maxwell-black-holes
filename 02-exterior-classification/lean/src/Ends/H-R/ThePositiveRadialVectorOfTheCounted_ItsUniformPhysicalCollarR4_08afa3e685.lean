import C30RSeatEndsTheActualCountedOrbitLogarithmAndItsOwnZeroTimeExponentialDetermineOneOriginalStationaryAffineTimeThatReadsEveryCoRotatingMaterialTimeOnTheEntireDeepSaturatedEnd
import C30RSeatEndsTheActuallyNormalizedOrdinaryGeneratorAndItsTrueEinsteinMaxwellTaylorRoomOwnOnePositiveCountingPacketWithTheLiteralSamePhysicalZeroTimeWriterAndNativeLogRadius
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE
import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
import RAY_ACTUAL_SHORTER_RELATIONS_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


private theorem a_true_unit_exponential_flight_of_twice_the_radius_identifies_the_actual_radial_derivative_and_propagates_its_own_coorientation
 (Q:ClassificationInput (M:=M) (S:=S))(p:M)(N k:TVec p)(r:ℝ)(rp:0<r)
 (null:Q.g p N N=0)(kNull:Q.g p k k=0)(kf:Q.g p k (Q.timeDirection p)<0)(cross:Q.g p k N=1)
 (long:Q.Flight 1 (p,(2*r) • N) (Q.actualExpPhase (p,(2*r) • N))):
 let J:=fun t:ℝ=>Q.actualExpBase (p,t • N)
 MDifferentiableAt RModel STModel J r ∧ Q.g (J r) (velocity J r) (velocity J r)=0 ∧
  0<Q.g (J r) (velocity J r) (Q.timeDirection (J r)):=by
 intro J
 let l:=2*r
 have lp:0<l:=mul_pos (by norm_num) rp
 have scaled:=long.affine_scale (inv_pos.mpr lp)
 have time:(1:ℝ)/l⁻¹=l:=by simp
 have initial:phaseScale l⁻¹ (p,l • N)=(p,N):=by
    change (p,l⁻¹ • (l • N))=(p,N)
    rw [smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
 change Q.Flight (1/l⁻¹) (phaseScale l⁻¹ (p,l • N)) _ at scaled
 rw [time,initial] at scaled
 obtain ⟨_,c,c0,_,geo⟩:=scaled
 have sub(t:ℝ)(ht:t∈Icc (0:ℝ) l):Q.Flight t (p,N) (c t):=
   ⟨ht.1,c,c0,rfl,fun x hx=>geo x ⟨hx.1,hx.2.trans ht.2⟩⟩
 have seen(t:ℝ)(ht:t∈Ioo (0:ℝ) l):J t=(c t).1:=by
   have unit := (sub t (Ioo_subset_Icc_self ht)).affine_scale ht.1
   rw [div_self ht.1.ne'] at unit
   have rel:Q.actualExpPhase (phaseScale t (p,N))=phaseScale t (c t):=Q.actualExpPhase_eq_of_true_flight unit
   have out:=congrArg (fun z:M×SpaceTimeModel=>z.1) rel
   exact out
 have hr:r∈Ioo (0:ℝ) l:=⟨rp,by dsimp [l];linarith only [rp]⟩
 have point:J r=(c r).1:=seen r hr
 have germ:J=ᶠ[𝓝 r]Prod.fst∘c:=by filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using seen t ht
 obtain ⟨smooth,jet⟩:=(geo r (Ioo_subset_Icc_self hr)).physical_jet
 have v:velocity J r=(c r).2:=by unfold velocity at jet ⊢;rw [germ.mfderiv_eq (I:=RModel) (I':=STModel)];exact jet
 have seg:=sub r (Ioo_subset_Icc_self hr)
 have en:Q.flightEnergy (c r)=0:=seg.energy_eq.symm.trans null
 have nonzero:(c r).2≠0:=by
   intro zero
   have eq:c r=((c r).1,0):=Prod.ext rfl zero
   have gc:Q.Flight r ((c r).1,0) (c r):=eq.symm ▸ Flight.rest (H:=Q) (c r).1 rp.le
   have van:N=0:=congrArg Prod.snd (seg.left gc)
   rw [van,map_zero] at cross;norm_num at cross
 have nz:Q.flightDirection (c r)≠0:=by
   intro ortho
   exact (not_lt_of_ge (actualLorentz_nullPerp_nonnegative Q.g Q.lorentz (c r).1 (c r).2 (Q.timeDirection (c r).1) nonzero en ortho)) (Q.timelike_direction _)
 have orient:0<Q.flightDirection (c r):=by
   apply lt_of_le_of_ne _ nz.symm
   apply le_of_not_gt
   intro backwards
   have causal:=future_null_on_flight (H:=Q) (fun x (hx:x∈Icc (0:ℝ) r)=>geo x ⟨hx.1,hx.2.trans hr.2.le⟩) rp.le en backwards 0 ⟨le_rfl,rp.le⟩
   rw [c0] at causal
   obtain ⟨A,rep⟩:=Q.lorentz p
   have impossible:=ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive (Q.g p) A rep (Q.timeDirection p) k N (Q.timelike_direction p) kNull.le kf null.le causal.2
   have pos:0<Q.g p k N:=cross.trans_gt zero_lt_one
   exact (not_lt_of_ge impossible) pos
 refine ⟨smooth.congr_of_eventuallyEq germ,?_,?_⟩
 · rw [point,v];exact en
 · rw [point,v];exact orient

/-- The sign uses the original future generator, its unit cross pairing and this actual null flight. In a past-labelled end the ambient input Q is the time-reversed H. -/
theorem the_actual_transverse_null_velocity_is_past_for_the_same_normalized_Gaussian_material_writer_of_either_original_time_orientation_on_one_whole_positive_physical_collar
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:ℝ)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up period ch D.P u V N κ):
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (w:ℝ×↥c.val)(r:ℝ)=>Q.actualExpBase (V w,r • N w)
 ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀w,MDifferentiableAt RModel STModel (J w) r ∧
   Q.g (J w r) (velocity (J w) r) (velocity (J w) r)=0 ∧
   0<Q.g (J w r) (velocity (J w) r) (Q.timeDirection (J w r)):=by
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 intro Q J
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,metric,_,fut,normal,_,_,_,d,dp,fly⟩:=model
 refine ⟨d/2,half_pos dp,?_⟩
 intro r hr w
 have l:2*r∈Ioo (-d) d:=⟨by linarith only [hr.1,dp],by linarith only [hr.2]⟩
 let k:=mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V w (1,0)
 have kk:Q.g (V w) k k=0:=by
   rw [show Q.g (V w) k k=H.actualOrdinarySectionForm (fun y:↥c.val=>y.val.val.point) w.2 0 0 from metric w (1,0) (1,0)]
   simp
 exact a_true_unit_exponential_flight_of_twice_the_radius_identifies_the_actual_radial_derivative_and_propagates_its_own_coorientation Q (V w) (N w) k r hr.1 (normal w).2.2 kk (fut w) (normal w).1 (fly (2*r) l w).1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_transverse_null_velocity_is_past_for_the_same_normalized_Gaussian_material_writer_of_either_original_time_orientation_on_one_whole_positive_physical_collar
