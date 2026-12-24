import C30RSeatEndsTheActualZeroTimeFieldsOnACompactAngularBodyGlueOnOneSignedRadiusAndTheSameStationaryMotionSuppliesAUniformSmoothPeriodicExtensionAtAllAffineTimesR4
import C30RSeatEndsEveryCountedOrdinaryGaussianEndCarriesSmoothExtensionsOfItsOwnThreeLiteralPhysicalADMPotentialsInTheVerySameOriginalMaterialExponentialAtEveryNativeAngleAndFiniteTime
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 Tod3.RestHarmonic Tod3.StationaryRicci WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*} [TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- In the very Gaussian selected by the physical end count, one signed smooth
triple on the original compact angular body reads the original ADM-normalized
electric, magnetic and twist potentials throughout the positive half, at every
real generator time. Its global signed extension has an actual common period. -/
theorem the_same_actual_counted_ordinary_gaussian_has_one_signed_periodic_smooth_triple_agreeing_with_all_three_literal_original_ADM_potentials_at_every_angle_and_every_real_affine_time
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)
 (ch:ChartedSpace Y ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
 (period:∃p>0,∀x∈c.val,F p x=x):
 letI:ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃p>0,∃δ>0,∃g:ℝ×(ℝ×↥c.val)→V₃,ContMDiff RRC 𝓘(ℝ,V₃) ∞ g ∧
  (∀r∈Ioo (0:ℝ) δ,∀v y,g (r,v,y)=(adm.electric (J r (v,y)),adm.magnetic (J r (v,y)),adm.twist (J r (v,y)))) ∧
  ∀r v y,g (r,v+p,y)=g (r,v,y):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 have physicalModel:=model
 obtain ⟨_,_,account,_,_,_,_,_,ps,_,_,_,_,_,_,_,_,half,_⟩:=physicalModel
 obtain ⟨p,pp,fix⟩:=period
 have pf(y:↥c.val):D.P.eval p y=y:=by
   have h(x:↥c.val):D.P.eval (orientedStationaryTime up p) x=x:=by
     apply Subtype.ext;rw [account]
     have eq:orientedStationaryTime up (orientedStationaryTime up p)=p:=by cases up <;> simp [orientedStationaryTime]
     rw [eq];exact fix _ x.property
   cases up
   · have h':∀x:↥c.val,D.P.eval (-p) x=x:=by simpa [orientedStationaryTime] using h
     calc D.P.eval p y=D.P.eval p (D.P.eval (-p) y):=congrArg (D.P.eval p) (h' y).symm
          _=D.P.eval (p+-p) y:=(D.P.add _ _ y).symm
          _=y:=by simp [D.P.zero]
   · simpa [orientedStationaryTime] using h y
 have pm(y:↥c.val):D.P.eval (-p) y=y:=by
   calc D.P.eval (-p) y=D.P.eval (-p) (D.P.eval p y):=congrArg (D.P.eval (-p)) (pf y).symm
        _=D.P.eval (-p+p) y:=(D.P.add _ _ y).symm
        _=y:=by simp [D.P.zero]
 have periodic(v:ℝ)(y:↥c.val):D.P.eval (-(v+p)) y=D.P.eval (-v) y:=by
   rw [show -(v+p)=-v+ -p by ring,D.P.add,pm]
 let f:=fun z:ℝ×(ℝ×↥c.val)=>(adm.electric (J z.1 z.2),adm.magnetic (J z.1 z.2),adm.twist (J z.1 z.2))
 obtain ⟨a,ap,j,jread,move,_⟩:=half
 have stat(r:ℝ)(hr:r∈Ioo (0:ℝ) a)(v:ℝ)(y:↥c.val):f (r,0,D.P.eval (-v) y)=f (r,v,y):=by
   let rr:↥(Ioo (0:ℝ) a):=⟨r,hr⟩
   let p':=j rr (v,y)
   have old:p'.val=J r (v,y):=jread rr _
   have mv:=move rr (-v) (v,y)
   have real:J r (0,D.P.eval (-v) y)=H.flow.eval (orientedStationaryTime up (-v)) p'.val:=by
     have m':(j rr (0,D.P.eval (-v) y)).val=H.flow.eval (orientedStationaryTime up (-v)) (j rr (v,y)).val:=by
       simpa only [add_neg_cancel] using mv
     exact (jread rr (0,D.P.eval (-v) y)).symm.trans m' 
   have hb:=adm.potentialsStationary p'.val p'.property (orientedStationaryTime up (-v))
   have hw:=adm.twistStationary p'.val p'.property (orientedStationaryTime up (-v))
   dsimp only [f];rw [real,hb.1,hb.2,hw,old]
 have loc(i:↥c.val):∃(U:Set (ℝ×↥c.val))(b:ℝ×↥c.val→V₃),IsOpen U ∧ ((0:ℝ),i)∈U ∧
    ContMDiffOn RC 𝓘(ℝ,V₃) ∞ b U ∧ ∀z∈U,0<z.1→b z=f (z.1,0,z.2):=by
   let e:=chartAt Y i
   obtain ⟨w,wp,δ,dp,E,B,Ψ,es,bs,ws,er,br,wr⟩:=
     every_actual_counted_ordinary_end_in_its_own_normalized_gaussian_room_extends_the_same_three_ADM_potentials_at_every_finite_generator_time_without_boundary_or_radial_inputs adm R F c D up T κ ch u V N model 0 i
   let O:=Metric.ball ((0:ℝ),e i) δ
   let U₀: Set (ℝ×↥c.val):=Prod.snd ⁻¹' e.source
   let L:=fun (z:ℝ×↥c.val)=>(z.1,(0:ℝ),e z.2)
   let U:=U₀ ∩ L ⁻¹' (Ioo (-w) w×ˢO)
   have uo:IsOpen U₀:=e.open_source.preimage continuous_snd
   have sm:ContMDiffOn RC 𝓘(ℝ,ℝ×(ℝ×Y)) ∞ L U₀:=by
     have es':ContMDiffOn RC PC ∞ (fun z:ℝ×↥c.val=>e z.2) U₀:=(contMDiffOn_chart (I:=PC) (x:=i)).comp contMDiff_snd.contMDiffOn (fun _ hz=>hz)
     exact (contMDiffOn_prod_module_iff L).2 ⟨contMDiff_fst.contMDiffOn,(contMDiffOn_prod_module_iff _).2 ⟨contMDiffOn_const,es'⟩⟩
   have oo:IsOpen U:=sm.continuousOn.isOpen_inter_preimage uo (isOpen_Ioo.prod Metric.isOpen_ball)
   have hi:((0:ℝ),i)∈U:=⟨mem_chart_source Y i,⟨⟨neg_lt_zero.mpr wp,wp⟩,Metric.mem_ball_self dp⟩⟩
   have cu:ContMDiffOn RC 𝓘(ℝ,ℝ×(ℝ×Y)) ∞ L U:=sm.mono (fun _ hz=>hz.1)
   have into:MapsTo L U (Ioo (-w) w×ˢO):=fun _ hz=>hz.2
   let g:=fun z:ℝ×↥c.val=>(E (L z),B (L z),Ψ (L z))
   refine ⟨U,g,oo,hi,(contMDiffOn_prod_module_iff g).2 ⟨(contMDiffOn_iff_contDiffOn.mpr es).comp cu into,
      (contMDiffOn_prod_module_iff _).2 ⟨(contMDiffOn_iff_contDiffOn.mpr bs).comp cu into,(contMDiffOn_iff_contDiffOn.mpr ws).comp cu into⟩⟩,?_⟩
   intro z hz hp
   have lo:L z∈Ioo (0:ℝ) w×ˢO:=⟨⟨hp,hz.2.1.2⟩,hz.2.2⟩
   have id:e.symm (e z.2)=z.2:=e.left_inv hz.1
   change (E (L z),B (L z),Ψ (L z))=_
   rw [er lo,br lo,wr lo]
   change (adm.electric (J z.1 (0,e.symm (e z.2))),adm.magnetic (J z.1 (0,e.symm (e z.2))),adm.twist (J z.1 (0,e.symm (e z.2))))=_
   rw [id]
 obtain ⟨d,dd,g,gs,owns,rep⟩:=
   the_actual_compact_stationary_angular_motion_extends_all_original_zero_time_potential_representatives_with_a_true_global_period_on_the_whole_signed_cylinder
    f (fun q:ℝ×↥c.val=>D.P.eval q.1 q.2) ps p a ap periodic stat loc
 exact ⟨p,pp,d,dd,g,gs,owns,rep⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_counted_ordinary_gaussian_has_one_signed_periodic_smooth_triple_agreeing_with_all_three_literal_original_ADM_potentials_at_every_angle_and_every_real_affine_time
