import C30RSeatSpin.ActualPurePhysicalReferenceWithItsSignedSmoothWidthR2
import C30RSeatEndsTheActualZeroTimeOrdinaryReferenceIsOnItsOwnPhysicalHorizonAndTheOriginalStationaryFieldIsTangentInTheSameGenuineFourDimensionalTubeR3
import C30RSeatEndsOriginalSourceRosterAtTheTrueCore
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_RADIAL_EXPONENTIAL_WITH_ANY_INITIAL_PHYSICAL_VECTOR_TENDS_TO_ITS_LAUNCH_POINT_R2

/-! Keep the full signed smooth and positive screen data **of the very same**
original affine reference used in the attached zero-time physical packet.
No second choice of angular labels, generator, transverse null or clock
is taken. Only the radius used for analysis may be shrunk. -/
namespace EMClassification.Tod3.Recovery.C30RSeatSpin
open Set Filter Function Metric Tod4 ClassificationInput EMClassification.C30RSeatEnds Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Keep the geometry that the ordinary source roster otherwise erases in
`Nonempty`. The packet used to count the true end and the positive chart used
for static recovery are produced by a single choice of material tube. -/
theorem kn_actual_the_ordinary_physical_reference_used_by_the_real_section_owns_its_own_positive_screen_and_smooth_signed_exponential
    (H:ClassificationInput (M:=M) (S:=S)) (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet) (up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    let C:=c.val
    let Q:=if up then H else H.horizonTimeReverse
    let q:=fun y:C=>y.val.val.point
    ∃(packet:PhysicalReferenceForOneOriginalMark R c)
      (ch:ChartedSpace (ℝ×ℝ) C) (u:C→ℝ) (V:ℝ×C→M)
      (N:(w:ℝ×C)→TVec (V w)) (ε:ℝ),
      letI:ChartedSpace (ℝ×ℝ) C:=ch
      let I:=𝓘(ℝ,ℝ×ℝ)
      let K:=RModel.prod I
      let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
      let dV:=fun w=>mfderiv K STModel V w
      0<ε ∧ packet.a≤ε ∧ IsManifold I ∞ C ∧
      ContMDiff I RModel ∞ u ∧ ContMDiff K STModel ∞ V ∧
      ContMDiff K I ∞ (fun w:ℝ×C=>packet.P.eval w.1 w.2) ∧
      (∀y,V (u y,y)=q y) ∧
      (∀w v v',H.g (V w) (dV w v) (dV w v')=H.actualOrdinarySectionForm q w.2 v.2 v'.2) ∧
      (∀y v,v≠0→0<H.actualOrdinarySectionForm q y v v) ∧
      (∃δ>0,∀r∈Ioo (-δ) δ,∀y:C,ContMDiffAt (RModel.prod K) STModel ∞ J (r,(0,y))) ∧
      (∀w,J (0,w)=V w) ∧
      (∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside) ∧
      (∀r∈Ioo (0:ℝ) ε,∀s w,J (r,(w.1+s,packet.P.eval s w.2))=
        H.flow.eval (orientedStationaryTime up s) (J (r,w))) ∧
      (∀w,V w∈closure H.outside ∧ ∃v:ℝ×(ℝ×ℝ),dV w v=H.T (V w)) ∧
      ∀x:↥(Ioo (0:ℝ) packet.a)×C,∃hx:J (x.1.val,(0,x.2))∈H.outside,
        packet.b x=H.actualOrbitProjection ⟨J (x.1.val,(0,x.2)),hx⟩ := by
  classical
  intro C Q q
  obtain ⟨ch,P,u,V,N,man,us,edge,ps,vs,metric,screen,smoothNative,ε,ep,j,h,read,shift,_,_,a,ap,ae,t,ht,cover,_,cont,inv,cross,esc,shelf⟩:=
    the_same_pure_entered_physical_reference_keeps_its_positive_screen_quotient_branches_and_exact_smooth_signed_zero_time_exponential R c up ord
  letI:ChartedSpace (ℝ×ℝ) C:=ch
  let X:=↥(Ioo (0:ℝ) a)×C
  let get:=fun r:↥(Ioo (0:ℝ) a)=>
    (⟨r.val,r.property.1,r.property.2.trans_le ae⟩:Ioo (0:ℝ) ε)
  let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
  let g:=fun z:X=>j (get z.1) (h (z.1.val,z.2),z.2)
  let b:=fun z:X=>H.actualOrbitProjection (j (get z.1) (0,z.2))
  have coverage:∀y:C,∀v>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 y.val.val,
      ∀p:H.outside,k.point=p.val→p∈R.sectionSet→
        ∃z:X,z.1.val<v ∧ z.1.val<t ∧ g z=p := by
    intro y v vp
    have atP:Tendsto (OriginalExteriorSideGerm.point:ActualS1OriginalLabel H→M)
        (𝓝 y.val.val) (𝓝 y.val.val.point):=OriginalExteriorSideGerm.point_continuous.continuousAt
    filter_upwards [atP.eventually (cover y univ univ_mem v vp)] with k served
    intro p hkp hp
    obtain ⟨r,rv,rt,z,_,here⟩:=served (hkp.symm ▸ p.property) (by simpa only [hkp] using hp)
    exact ⟨(r,z),rv,rt,Subtype.ext (here.trans hkp)⟩
  let pack:PhysicalReferenceForOneOriginalMark R c:=
    ⟨a,t,ht.1,ht.2,P,h,g,b,fun z hz=>cross z.1 hz z.2,coverage,cont,inv,esc,shelf⟩
  letI:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C:=man
  have sym:Q.g=H.g:=by cases up <;> rfl
  have enter:∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside:=by
    intro r hr w
    have rr:(j ⟨r,hr⟩ w).val=J (r,w):=read ⟨r,hr⟩ w
    rw [←rr]
    exact (j ⟨r,hr⟩ w).property
  have equiv:∀r∈Ioo (0:ℝ) ε,∀s w,J (r,(w.1+s,P.eval s w.2))=
      H.flow.eval (orientedStationaryTime up s) (J (r,w)):=by
    intro r hr s w
    exact (read ⟨r,hr⟩ _).symm.trans
      ((shift ⟨r,hr⟩ s w).trans (congrArg (H.flow.eval _) (read ⟨r,hr⟩ _)))
  let l:Filter ℝ:=𝓝[>] (0:ℝ)
  letI:NeBot l:=show NeBot (𝓝[>] (0:ℝ)) from inferInstance
  have small:∀ᶠ r in l,r∈Ioo (0:ℝ) ε:=by
    have pt:∀ᶠ r in l,0<r:=show Ioi (0:ℝ)∈l from self_mem_nhdsWithin
    have mt:∀ᶠ r:ℝ in 𝓝 (0:ℝ),r<ε:=Iio_mem_nhds ep
    exact pt.and (mt.filter_mono nhdsWithin_le_nhds)
  have arrival(w:ℝ×C):Tendsto (fun r:ℝ=>J (r,w)) l (𝓝 (V w)):=
    (Q.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base (V w) (N w)).mono_left
      nhdsWithin_le_nhds
  have close(w:ℝ×C):V w∈closure H.outside:=
    isClosed_closure.mem_of_tendsto (arrival w) (small.mono fun r hr=>subset_closure (enter r hr w))
  have move(s:ℝ)(w:ℝ×C):V (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (V w):=by
    let t:=orientedStationaryTime up s
    have cc:Continuous (H.flow.eval t):=
      H.flow_smooth.continuous.comp (continuous_const.prodMk continuous_id)
    have d₁:Tendsto (fun r:ℝ=>H.flow.eval t (J (r,w))) l (𝓝 (V (w.1+s,P.eval s w.2))):=
      (arrival (w.1+s,P.eval s w.2)).congr' (small.mono fun r hr=>equiv r hr s w)
    have d₂:Tendsto (fun r:ℝ=>H.flow.eval t (J (r,w))) l (𝓝 (H.flow.eval t (V w))):=
      cc.continuousAt.tendsto.comp (arrival w)
    exact tendsto_nhds_unique d₁ d₂
  have tangent:=the_original_stationary_vector_is_in_the_true_material_tangent_image H up P V ps vs move
  refine ⟨pack,ch,u,V,N,ε,ep,ae,man,us,vs,ps,edge,?_,screen,smoothNative,?_,enter,equiv,fun w=>⟨close w,tangent w⟩,?_⟩
  · intro w v v'
    exact (congrArg (fun g:MetricField M=>g _ _ _) sym.symm).trans (metric w v v')
  · intro w
    change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
    rw [zero_smul]
    exact congrArg Prod.fst (Q.actualExpPhase_zero_launch _)
  · intro x
    have hread:(j (get x.1) (0,x.2)).val=J (x.1.val,(0,x.2)):=read (get x.1) (0,x.2)
    have hx:J (x.1.val,(0,x.2))∈H.outside:=by
      rw [←hread]
      exact (j (get x.1) (0,x.2)).property
    refine ⟨hx,?_⟩
    change H.actualOrbitProjection (j (get x.1) (0,x.2))=_
    exact congrArg H.actualOrbitProjection (Subtype.ext hread)


end
end EMClassification.Tod3.Recovery.C30RSeatSpin

#print axioms EMClassification.Tod3.Recovery.C30RSeatSpin.kn_actual_the_ordinary_physical_reference_used_by_the_real_section_owns_its_own_positive_screen_and_smooth_signed_exponential
