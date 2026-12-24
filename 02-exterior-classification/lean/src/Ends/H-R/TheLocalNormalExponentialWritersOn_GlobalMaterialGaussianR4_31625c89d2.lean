import C30RSeatEndsEachNativeCompletedAngularRoomWritesAGenuineSmoothPositiveQuadrantNormalFlightInTheOriginalDOCWithBothPhysicalTensorsAndOneFullRankSpacetimeChartR5
import C30RSeatEndsTheGenuinePositiveSpacetimeReadingsOfAnyTwoActualFixedGaussianArmWritersAgreeAsGermsOnEveryCommonOriginalAngularRestEvenWithoutAPhysicalFootR4
import C30RSeatEndsTheSameGaussianArmReadsItsTwoNormalParametersAndEveryNearbyAngularLabelInBothOfItsActualChartDomainsIncludingAtTheCornerR3
open Set Filter Metric Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput GeodesicPath Tod4 Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
def nativeArmOriginalCenter (i:C):E:=((chartAt Ω i) i).1 • eAxis 2+((chartAt Ω i) i).2 • eAxis 3

/-- Data for one FIXED native completed metric chart. The IVP and the
inverse chart stored here are chosen only once; they are not selected
anew for each requested overlap. -/
structure ActualNativeGaussianFermiWriter (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C) where
  O : Opens E
  center : nativeArmOriginalCenter i∈O
  G : Cov2
  F : Cov2
  differentiable : ∀a b,ContDiffOn ℝ ∞ (fun z=>G z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>F z a b) O
  negative : ∀z∈O,(G z).det<0
  form : ActualRegisteredNormalFormOfTheCompletedArm κ T G O
  raw : ∀z∈O,0<z 0→0<z 1→let I:=actualArmSpacetimeRead J κ i
    PhysicalRegularAt I z ∧ I z∈H.outside ∧ G z=restMassActualNativeSpacetimeTensorPull I H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull I H.F z
  A : ActualChartIVP G O (nativeArmOriginalCenter i)
  e : OpenPartialHomeomorph E E
  U : Opens E
  zero : nativeArmOriginalCenter i∈U
  source : (U:Set E)⊆e.source
  exactFlight : ∀z,e z=A.exp (actualCornerFootPart z,actualCornerTwoNormalPart z)
  base : e (nativeArmOriginalCenter i)=nativeArmOriginalCenter i
  regular : ContDiffOn ℝ ∞ e U
  properties : ∀z∈U,(actualCornerFootPart z,actualCornerTwoNormalPart z)∈A.domain ∧
    ((0<(e z) 0 ∧ 0<(e z) 1)↔(0<z 0 ∧ 0<z 1)) ∧
    (0<z 0→0<z 1→let I:=actualArmSpacetimeRead J κ i
      PhysicalRegularAt (I∘e) z ∧ (I∘e) z∈H.outside ∧
      G (e z)=restMassActualNativeSpacetimeTensorPull I H.g (e z) ∧ F (e z)=restMassActualNativeSpacetimeTensorPull I H.F (e z) ∧
      ∀t∈Ioc (0:ℝ) 1,let ξ:=(A.unitArc (actualCornerFootPart z,actualCornerTwoNormalPart z) t).1
        ξ∈O ∧ 0<ξ 0 ∧ 0<ξ 1 ∧ I ξ∈H.outside)

theorem each_actual_registered_smooth_Gaussian_wedge_writes_one_fixed_original_normal_exponential_chart_using_only_its_own_completed_metric_and_genuine_material_domain
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)
    (O:Opens E)(ctr:nativeArmOriginalCenter i∈O)(G F:Cov2)
    (gs:∀a b,ContDiffOn ℝ ∞ (fun z=>G z a b) O ∧ ContDiffOn ℝ ∞ (fun z=>F z a b) O)
    (ng:∀z∈O,(G z).det<0)(nf:ActualRegisteredNormalFormOfTheCompletedArm κ T G O)
    (phys:∀z∈O,0<z 0→0<z 1→let I:=actualArmSpacetimeRead J κ i;PhysicalRegularAt I z ∧ I z∈H.outside ∧
      G z=restMassActualNativeSpacetimeTensorPull I H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull I H.F z):
    ∃D:ActualNativeGaussianFermiWriter H J κ T i,D.O=O ∧ D.G=G ∧ D.F=F:=by
  obtain ⟨A,e,U,uo,uz,us,w,base,reg,read⟩:=
    the_signed_completed_angular_room_of_the_registered_arm_itself_owns_one_smooth_full_rank_simultaneous_normal_flight_and_its_whole_positive_quadrant_lies_in_the_original_spacetime H κ T G F O O.isOpen _ ctr (by simp [nativeArmOriginalCenter,eAxis]) (by simp [nativeArmOriginalCenter,eAxis]) (actualArmSpacetimeRead J κ i) (fun a b=>(gs a b).1) ng nf phys
  exact ⟨⟨O,ctr,G,F,gs,ng,nf,phys,A,e,⟨U,uo⟩,uz,us,w,base,reg,read⟩,rfl,rfl,rfl⟩

theorem all_the_fixed_normal_flights_of_one_real_Gaussian_arm_have_identical_original_spacetime_values_on_every_incident_angular_overlap_without_a_material_event_at_the_vertex
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(B:∀i:C,ActualNativeGaussianFermiWriter H J κ T i):
    let U:=fun i=>nativeArmAngularFootroom i (((B i).O:Set E)∩(B i).U)
    let I:=fun (i:C)(z:Ω×C)=>actualArmSpacetimeRead J κ i ((B i).e (nativeArmNormalCoord i z))
    (∀i,IsOpen (U i) ∧ i∈U i) ∧
    (∀i y,y∈U i→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→I i z∈H.outside) ∧
    (∀i j y,y∈U i→y∈U j→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→I i z=I j z):=by
  intro U I
  have whole(i:C):IsOpen (U i) ∧ i∈U i:=
    ⟨nativeArmAngularFootroom_isOpen i _ ((B i).O.isOpen.inter (B i).U.isOpen),
     nativeArmAngularFootroom_contains_the_original_center i _ ⟨(B i).center,(B i).zero⟩⟩
  have price(i y:C)(hy:y∈U i):∀ᶠ z:Ω×C in 𝓝 (0,y),nativeArmNormalCoord i z∈(B i).U:=
    (nativeArmNormalCoord_continuousAt i _ hy.1) ((B i).U.isOpen.mem_nhds hy.2.2)
  refine ⟨whole,?_,?_⟩
  · intro i y hy
    filter_upwards [price i y hy] with z hz
    intro a b
    obtain ⟨p,q,_⟩:=nativeArmNormalCoord_values i z
    exact ((B i).properties _ hz).2.2 (p.symm ▸ a) (q.symm ▸ b) |>.2.1
  · intro i j y hi hj
    let D:=B i;let E':=B j;let s:=nativeArmNormalCoord i (0,y);let φ:=originalGaussianMovingArmChange κ 0 (fun (_:ℝ)(b:C)=>b) i j
    obtain ⟨si0,si1,sAng⟩:=nativeArmNormalCoord_values i ((0:Ω),y)
    have ang:(s 2,s 3)=chartAt Ω i y:=sAng
    have ci:(s 2,s 3)∈(chartAt Ω i).target:=ang.symm ▸ (chartAt Ω i).map_source hi.1
    have sj:(chartAt Ω i).symm (s 2,s 3)∈(chartAt Ω j).source:=by rw [ang,(chartAt Ω i).left_inv hi.1];exact hj.1
    have idφ:φ s=nativeArmNormalCoord j (0,y):=nativeArmNormalCoord_stationary_relabelling_at_zero_time κ i j _ hi.1
    have ds:∀w∈D.U,(actualCornerFootPart w,actualCornerTwoNormalPart w)∈D.A.domain:=fun w hw=>(D.properties w hw).1
    have ds':∀w∈E'.U,(actualCornerFootPart w,actualCornerTwoNormalPart w)∈E'.A.domain:=fun w hw=>(E'.properties w hw).1
    have sv : φ s ∈ E'.O:=by rw [idφ]; exact hj.2.1
    have db : (actualCornerFootPart (φ s),actualCornerTwoNormalPart (φ s))∈E'.A.domain:=by rw [idφ]; exact ds' _ hj.2.2
    have path:∀ᶠ z:E in 𝓝 s,0<z 0→0<z 1→∀t∈Ioc (0:ℝ) 1,
        0<(D.A.unitArc (actualCornerFootPart z,actualCornerTwoNormalPart z) t).1 0 ∧ 0<(D.A.unitArc (actualCornerFootPart z,actualCornerTwoNormalPart z) t).1 1:=by
      filter_upwards [D.U.isOpen.mem_nhds hi.2.2] with z hz
      intro a b t ht
      have v:=((D.properties z hz).2.2 a b).2.2.2.2 t ht
      exact ⟨v.2.1,v.2.2.1⟩
    obtain ⟨_,_,_,_,_,_,symD⟩:=D.form
    obtain ⟨_,_,_,_,_,_,symE⟩:=E'.form
    have Q:=any_two_chosen_actual_arm_writers_on_overlapping_native_angular_rooms_have_one_and_the_same_physical_normal_flight_on_the_entire_open_quadrant_near_each_common_rest H κ J i j D.G D.F E'.G E'.F D.O E'.O D.O.isOpen E'.O.isOpen D.differentiable E'.differentiable D.negative E'.negative symD symE _ _ D.A E'.A
      (fun z hz a b=>⟨(D.raw z hz a b).1,(D.raw z hz a b).2.2⟩)
      (fun z hz a b=>⟨(E'.raw z hz a b).1,(E'.raw z hz a b).2.2⟩)
      s si0 si1 hi.2.1 sv ci sj (ds _ hi.2.2) db path
    have hit:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2∈(chartAt Ω i).source:=continuous_snd.continuousAt ((chartAt Ω i).open_source.mem_nhds hi.1)
    have localQ:=(nativeArmNormalCoord_continuousAt i (0,y) hi.1).tendsto.eventually Q
    filter_upwards [localQ,hit] with z eq zi
    intro a b
    obtain ⟨pa,pb,_⟩:=nativeArmNormalCoord_values i z
    have qe:=(eq (pa.symm ▸ a) (pb.symm ▸ b)).2
    rw [nativeArmNormalCoord_stationary_relabelling_at_zero_time κ i j z zi,←D.exactFlight,←E'.exactFlight] at qe
    exact qe
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_registered_smooth_Gaussian_wedge_writes_one_fixed_original_normal_exponential_chart_using_only_its_own_completed_metric_and_genuine_material_domain
#print axioms EMClassification.C30RSeatEnds.all_the_fixed_normal_flights_of_one_real_Gaussian_arm_have_identical_original_spacetime_values_on_every_incident_angular_overlap_without_a_material_event_at_the_vertex
