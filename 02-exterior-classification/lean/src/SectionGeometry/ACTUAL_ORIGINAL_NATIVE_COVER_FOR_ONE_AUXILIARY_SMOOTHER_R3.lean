import TOD4_S1_ACTUAL_NATIVE_BOREL_SMOOTHER_ON_COMPACT_CONTROLLED_IVP_ROOM
import TOD4_S1_ACTUAL_ALL_NATIVE_TANGENT_ROOMS_ONE_RADIAL_BUMP_R2
import TOD4_S1_ACTUAL_AUXILIARY_METRIC_NATIVE_CONNECTION_AND_RECHART_R2

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.StationaryRicci
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualS1AuxiliaryNativeTube (p : M) (O : Set M) : Set SpaceTimeModel :=
  (extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' O

structure ActualS1AuxiliaryBorelRoom
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (p : M) where
  A : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V p) (actualS1AuxiliaryNativeTube p O) (extChartAt STModel p p)
  U : Set SpaceTimeModel
  K : Set SpaceTimeModel
  δ : ℝ
  Uo : IsOpen U
  pU : extChartAt STModel p p∈U
  Kc : IsCompact K
  UK : U⊆K
  Ktube : K⊆actualS1AuxiliaryNativeTube p O
  δpos : 0<δ
  domain : ∀ x∈K,∀ v : SpaceTimeModel,‖v‖≤δ→(x,v)∈A.domain
  smoother : ∀ (ρ : GeodesicState→ℝ),ContDiffOn ℝ ∞ ρ ((actualS1AuxiliaryNativeTube p O)×ˢuniv)→
         (∀ x∈K,∀ v : SpaceTimeModel,δ<‖v‖→ρ (x,v)=0)→
      ∀ (f : SpaceTimeModel→ℝ),Measurable f→∀ m : ℝ,(∀ y,0≤f y)→(∀ y,f y≤m)→
        ContDiffOn ℝ ∞ (fun x=>∫ v,ρ (x,v)*f (A.exp (x,v))) U

def ActualS1AuxiliaryBorelRoom.ambient
    {H : ClassificationInput (M:=M) (S:=S)} {V : (y : M)→TVec y} {O : Set M} {p : M}
    (R : ActualS1AuxiliaryBorelRoom H V O p) : Set M :=
  (extChartAt STModel p).source ∩ (extChartAt STModel p) ⁻¹' R.U

theorem ClassificationInput.actualS1_auxiliary_native_borel_room_from_same_positive_metric
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (p : M) (P : p∈O) :
    Nonempty (ActualS1AuxiliaryBorelRoom H V O p) := by
  let e := extChartAt STModel p
  have Q : e p∈actualS1AuxiliaryNativeTube p O := ⟨e.map_source (mem_extChartAt_source p),by
    change e.symm (e p)∈O
    rwa [e.left_inv (mem_extChartAt_source p)]⟩
  obtain ⟨To,gs,reg,_,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p O Oo KT VS
  obtain ⟨A,U,K,δ,Uo,pU,Kc,UK,KT',d0,dom,sm⟩ :=
    actualS1_local_borel_smoother_with_original_compact_IVP_room (H.actualS1AuxiliaryWrittenMetric V p)
      (actualS1AuxiliaryNativeTube p O) To (e p) Q gs (fun x X=>(reg x X).2.1)
  exact ⟨⟨A,U,K,δ,Uo,pU,Kc,UK,KT',d0,dom,sm⟩⟩

set_option maxHeartbeats 1200000 in
/-- One original compact set has finitely many genuine Borel chart
IVPs and exactly one radial tangent profile over them all. Its
nonzero vectors belong to the IVP domains, its mass is positive,
and the finite physical interiors cover the original compact. -/
theorem ClassificationInput.actualS1_original_compact_has_finite_native_radial_smoother_cover
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (K : Set M) (Kc : IsCompact K) (KO : K⊆O) :
    ∃ (R : (p : K)→ActualS1AuxiliaryBorelRoom H V O p.val) (F : Finset K) (ψ : ℝ→ℝ),
      ContDiff ℝ ∞ ψ ∧ (∀ t,0≤ψ t) ∧ ψ 0=1 ∧
      (∀ x∈K,∃ p∈F,x∈(R p).ambient) ∧
      ∀ p∈F,let G := H.actualS1AuxiliaryWrittenMetric V p.val
        let ρ := actualS1MetricRadialDensity G ψ
        ContDiffOn ℝ ∞ ρ ((actualS1AuxiliaryNativeTube p.val O)×ˢuniv) ∧
          ∀ x∈(R p).K,
            (∀ v : SpaceTimeModel,(R p).δ<‖v‖→ρ (x,v)=0) ∧
            (∀ v : SpaceTimeModel,ρ (x,v)≠0→(x,v)∈(R p).A.domain) ∧
            Integrable (fun v=>ρ (x,v)) volume ∧ 0<∫ v,ρ (x,v) := by
  classical
  let R (p : K) := Classical.choice
    (H.actualS1_auxiliary_native_borel_room_from_same_positive_metric V O Oo KT VS p.val (KO p.property))
  have Ro (p : K) : IsOpen (R p).ambient :=
    (continuousOn_extChartAt p.val).isOpen_inter_preimage (isOpen_extChartAt_source p.val) (R p).Uo
  have self (p : K) : p.val∈(R p).ambient := ⟨mem_extChartAt_source _,(R p).pU⟩
  obtain ⟨F,cov⟩ := Kc.elim_finite_subcover (fun p : K=>(R p).ambient) Ro
    (fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,self ⟨x,X⟩⟩)
  let G (p : K) := H.actualS1AuxiliaryWrittenMetric V p.val
  let W (p : K) := actualS1AuxiliaryNativeTube p.val O
  have data (p : K) := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p.val O Oo KT VS
  obtain ⟨ψ,ψS,ψ0,ψz,den⟩ := actualS1_finite_native_rooms_one_radial_bump F G W
    (fun p=>(R p).K) (fun p=>(R p).δ) (fun p _=>(R p).δpos) (fun p _=>(data p).1)
    (fun p _=>(R p).Kc) (fun p _=>(R p).Ktube) (fun p _=>(data p).2.1)
    (fun p _ x X=>((data p).2.2.1 x X).2.1)
    (fun p _=>(actual_chartMetricCLM_smooth _ _ (data p).2.1).continuousOn)
    (fun p _=>(data p).2.2.2.1)
  refine ⟨R,F,ψ,ψS,ψ0,ψz,?_,?_⟩
  · intro x X
    obtain ⟨p,h⟩ := mem_iUnion.mp (cov X)
    obtain ⟨P,Q⟩ := mem_iUnion.mp h
    exact ⟨p,P,Q⟩
  · intro p P G ρ
    refine ⟨(den p P).1,fun x X=>?_⟩
    obtain ⟨bound,i,pos⟩ := (den p P).2 x X
    exact ⟨bound,fun v n=>(R p).domain x X v (le_of_not_gt fun h=>n (bound v h)),i,pos⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_auxiliary_native_borel_room_from_same_positive_metric
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_has_finite_native_radial_smoother_cover
