import C30RSeatEndsTheSameOriginalOrdinaryArmFermiWriterAndTheWholeBalancedReferenceAgreeAtEveryGenuineHeightInAnyFixedCompactLogarithmicStripOnASingleMarkedGermR3
import C30RSeatEndsTheTruePositiveQuadrantOfACompletedOrdinaryMissingArmHasASmoothPhysicallyTimelikeLogarithmUniformOnAnActualFiniteStripOfItsOriginalAngularLabelsR4
import C30RSeatEndsOneMeasuredPeriodOfEitherTimelikeOrientationInTheOriginalMissingArmDeterminesTheUniqueActualSectionHeightOnItsEntirePhysicalLogarithmicFibreR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod3.RestHarmonic Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)

/-- On either genuinely missing ordinary arm the stationary logarithmic
curve is timelike even when the zero-time chart ceases to exist at its
axis origin. Only its physical positive finite period is differentiated;
every other height is transported by the real original isometry. -/
theorem each_original_ordinary_arm_of_the_same_balanced_partial_component_has_a_unique_material_log_time_on_the_closed_actual_acausal_section_without_a_bound_on_its_cut_height
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(up:Bool)(V:Set (edgeOf R.sectionSet))
 (vc:V⊆c.val)(vo:IsOpen V)(inv:∀s y,y∈V→P s y∈V)(T a:ℝ)(tp:0<T)(kp:0<Real.log a/T)(D:↥V→Set ↥V)(write:↥V→Ω×↥V→M)
 (src:ActualNamedPositiveProductRadiusCutWithItsLiteralRegisteredReaders R P k U b up V inv T a D write)
 (F:StationaryFlow ↥c.val)(period:∀y,F.eval T y=y)(f:Ω×↥c.val→M)(w:↥c.val→ℝ)(wc:Continuous w)(d:ℝ)(dp:0<d)
 (i:V)(glued:∀ᶠ z:Ω×↥V in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,⟨z.2.val,vc z.2.property⟩)=write i z):
 let κ:=Real.log a/T;let price:=fun y:↥c.val=>Real.exp (-w y)
 let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (price z.2) z.1,z.2)
 (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
   0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y)))→
 ∀ᶠ z:ℝ×↥c.val in 𝓝 (0,(⟨i.val,vc i.property⟩:↥c.val)),0<z.1→∀s t:ℝ,
 H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2)) ∈ closure ((Subtype.val:H.outside→M) '' R.sectionSet)→
 H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2)) ∈ closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t:=by
 classical
 intro κ price G each
 obtain ⟨ch,man,V₀,J,t₀,pack,v,vsm,vp,room,reg,sm,ts,rp,j0,move,side,all⟩:=src
 letI :ChartedSpace Ω V:=ch
 letI :IsManifold 𝓘(ℝ,Ω) ∞ V:=man
 let ι:↥V→↥c.val:=fun t=>⟨t.val,vc t.property⟩
 have ic:Continuous ι:=continuous_subtype_val.subtype_mk _
 let ρ:=fun x:↥V=>price (ι x)
 have pc:Continuous price:=Real.continuous_exp.comp wc.neg
 let v₀:=fun y:↥V=>v y*ρ y
 have vC:Continuous v₀:=vsm.continuous.mul (pc.comp ic)
 have vP(y:↥V):0<v₀ y:=mul_pos (vp y) (Real.exp_pos _)
 let A:=fun y:↥V=>if up then v₀ y else (v₀ y)⁻¹
 let B:=fun y:↥V=>if up then (v₀ y)⁻¹ else v₀ y
 have ab:Continuous A ∧ Continuous B ∧ 0<A i ∧ 0<B i:=by
   have vi:=vC.inv₀ (fun y=>(vP y).ne')
   cases up
   · exact ⟨vi,vC,inv_pos.mpr (vP i),vP i⟩
   · exact ⟨vC,vi,vP i,inv_pos.mpr (vP i)⟩
 let Ψ:=fun z:Ω×↥V=>actualArmSpacetimeRead J κ i ((pack i).e (nativeArmNormalCoord i z))
 have written:∀ᶠ z:Ω×↥V in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,ι z.2)=Ψ (actualOrientedArmNormalPair up v z):=by
   filter_upwards [glued] with z eq using fun x y=>(eq x y).trans (reg i z)
 let L:=κ*T
 have lp:0<L:=mul_pos kp tp
 let orbit:=fun (r:ℝ)(y:↥V)(s:ℝ)=>H.flow.eval (orientedStationaryTime up s/κ) (G ((r,r),F.eval (-(orientedStationaryTime up s/κ)) (ι y)))
 obtain ⟨per,eq⟩:=the_balanced_spacetime_orbit_has_the_actual_two_opposite_exponential_fermi_columns_uniformly_on_each_bounded_strip_at_every_original_ordinary_arm_label H F f price pc (fun _=>Real.exp_pos _) ι ic up i v vp Ψ written κ T d kp dp period each
 let K:=Icc (-1:ℝ) (L+1)
 have strip:=the_actual_stationary_missing_arm_writer_has_a_regular_timelike_log_fibre_on_each_finite_time_strip_uniformly_over_a_single_positive_radial_angular_germ H J κ T i (pack i) A B ab.1.continuousAt ab.2.1.continuousAt ab.2.2.1 ab.2.2.2 (Icc 0 L) isCompact_Icc
 let g:=fun (r s:ℝ)(y:↥c.val)=>H.flow.eval s (G ((r,r),F.eval (-s) y))
 let result:=fun z:ℝ×↥c.val=>0<z.1→∀s t:ℝ,g z.1 s z.2∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→g z.1 t z.2∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t
 have germ:∀ᶠ z:ℝ×↥V in 𝓝 (0,i),result (z.1,ι z.2):=by
   filter_upwards [eq K isCompact_Icc,strip] with z same timelike
   intro pos
   let c1:=orbit z.1 z.2
   let c2:=fun t:ℝ=>Ψ ((z.1*(A z.2*Real.exp t),z.1*(B z.2*Real.exp (-t))),z.2)
   have obs:∀t∈Icc 0 L,ContMDiffAt RModel STModel ∞ c1 t ∧ H.g (c1 t) (velocity c1 t) (velocity c1 t)<0:=by
     intro t ht
     have nbh:K∈𝓝 t:=Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
     have co:c1=ᶠ[𝓝 t] c2:=by filter_upwards [nbh] with l hl using same pos l hl
     obtain ⟨_,smooth0,neg0⟩:=timelike pos t ht
     have s2:ContMDiffAt RModel STModel ∞ c2 t:=smooth0
     have n2:H.g (c2 t) (velocity c2 t) (velocity c2 t)<0:=neg0
     refine ⟨s2.congr_of_eventuallyEq co,?_⟩
     change H.g (c1 t) (mfderiv RModel STModel c1 t (1:ℝ)) (mfderiv RModel STModel c1 t (1:ℝ))<0
     rw [co.mfderiv_eq,co.self_of_nhds];exact n2
   have unique:=the_true_stationary_period_propagates_an_unoriented_regular_timelike_logarithmic_arc_to_every_height_where_the_same_original_acausal_section_can_cut_it_only_once H c1 (orientedStationaryTime up T) L lp (per _ _) obs R.sectionSet R.acausal
   let re:=fun s:ℝ=>orientedStationaryTime up (κ*s)
   have rd(s:ℝ):orientedStationaryTime up (re s)/κ=s:=by cases up <;> simp [re,orientedStationaryTime] <;> exact (div_eq_iff kp.ne').mpr (mul_comm _ _)
   have read(s:ℝ):c1 (re s)=g z.1 s (ι z.2):=by dsimp only [c1,orbit,g];rw [rd]
   intro s t hs ht
   have h:=unique (re s) (re t) ((read s).symm ▸ hs) ((read t).symm ▸ ht)
   exact (rd s).symm.trans ((congrArg (fun u=>orientedStationaryTime up u/κ) h).trans (rd t))
 let y:=ι i
 let p:=originalMaterialOpenLift (C:=↥c.val) Subtype.val V i
 have py:p y=i:=originalMaterialOpenLift_val Subtype.val V i y i.property
 have p0:Tendsto p (𝓝 y) (𝓝 i):=originalMaterialOpenLift_tendsto Subtype.val continuous_subtype_val V vo i y i.property
 have tp':Tendsto (fun z:ℝ×↥c.val=>(z.1,p z.2)) (𝓝 (0,y)) (𝓝 (0,i)):=continuous_fst.continuousAt.tendsto.prodMk_nhds (p0.comp continuous_snd.continuousAt.tendsto)
 have near:∀ᶠ z:ℝ×↥c.val in 𝓝 (0,y),z.2.val∈V:=((continuous_subtype_val.comp continuous_snd).tendsto ((0:ℝ),y)).eventually (vo.mem_nhds i.property)
 filter_upwards [tp'.eventually germ,near] with z h inz
 have id':ι (p z.2)=z.2:=by rw [show p z.2=(⟨z.2.val,inz⟩:V) from originalMaterialOpenLift_val Subtype.val V i z.2 inz]
 change result (z.1,ι (p z.2)) at h
 exact (show result (z.1,z.2) from id' ▸ h)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_original_ordinary_arm_of_the_same_balanced_partial_component_has_a_unique_material_log_time_on_the_closed_actual_acausal_section_without_a_bound_on_its_cut_height
