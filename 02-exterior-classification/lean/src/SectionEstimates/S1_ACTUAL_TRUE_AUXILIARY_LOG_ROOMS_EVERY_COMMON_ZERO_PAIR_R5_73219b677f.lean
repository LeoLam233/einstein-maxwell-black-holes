import TOD4_TOD5_S1_ACTUAL_SAME_TRUE_SMALL_INWARD_LOG_DISPLACEMENT_IS_COVARIANT_ACROSS_NATIVE_ROOMS
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_AUXILIARY_LOG_IS_SMOOTH_ON_A_WHOLE_OPEN_NEAR_DIAGONAL_PAIR_ROOM_R4

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3600000 in
/-- For the same true auxiliary exponential, near any shared physical
zero pair the two native inverse charts choose the same actual
tangent displacement. All transported initial vectors are kept
in the receiving inverse room by openness at the zero pair. -/
theorem ClassificationInput.actualS1_near_a_common_physical_zero_pair_native_log_rooms_choose_one_true_tangent
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ y∈O,H.g y (V y) (V y)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p q x : M) (P : x∈(extChartAt STModel p).source) (Q : x∈(extChartAt STModel q).source)
    {Op Oq : Set SpaceTimeModel} {zp zq : SpaceTimeModel}
    (A : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V p) Op zp)
    (B : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V q) Oq zq)
    (AP : Op⊆(extChartAt STModel p).target∩(extChartAt STModel p).symm ⁻¹' O)
    (BQ : Oq⊆(extChartAt STModel q).target∩(extChartAt STModel q).symm ⁻¹' O)
    (E F : OpenPartialHomeomorph GeodesicState GeodesicState)
    (Er : ∀ z,E z=(z.1,A.exp z)) (Fr : ∀ z,F z=(z.1,B.exp z)) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    let r := H.rechart p q
    let a : GeodesicState := (e x,e x)
    let b : GeodesicState := (f x,f x)
    a∈E.target→b∈F.target→E.symm a=(e x,0)→F.symm b=(f x,0)→
    (e x,0)∈A.domain→(f x,0)∈B.domain→
    ∀ᶠ d : GeodesicState in 𝓝 a,
      let y := e.symm d.1
      let u := (E.symm d).2
      let v := (F.symm (r d.1,r d.2)).2
      chartBackward p y u=chartBackward q y v := by
  intro e f r a b aE bF az bz ad bd
  have ez : e x∈e.target := e.map_source P
  have R : r (e x)=f x := H.rechart_val P q
  have base (w : SpaceTimeModel) (W : w∈e.target) :
      r w=f (e.symm w) := by
    have A := H.rechart_val (e.map_target W) q
    change r (e (e.symm w))=f (e.symm w) at A
    rwa [e.right_inv W] at A
  have rS : ContDiffAt ℝ ∞ r (e x) := by
    apply H.actual_rechart_smooth_on_original_overlap p q ez
    rwa [e.left_inv P]
  have rC : ContinuousAt r (e x) := rS.continuousAt
  let d' (d : GeodesicState) : GeodesicState := (r d.1,r d.2)
  have cf : ContinuousAt (Prod.fst : GeodesicState→SpaceTimeModel) a := continuous_fst.continuousAt
  have cs : ContinuousAt (Prod.snd : GeodesicState→SpaceTimeModel) a := continuous_snd.continuousAt
  have r₁ : ContinuousAt (r∘(Prod.fst : GeodesicState→SpaceTimeModel)) a := by
    apply ContinuousAt.comp
    · exact rC
    · exact cf
  have r₂ : ContinuousAt (r∘(Prod.snd : GeodesicState→SpaceTimeModel)) a := by
    apply ContinuousAt.comp
    · exact rC
    · exact cs
  have d'C : ContinuousAt d' a := r₁.prodMk r₂
  have d'0 : d' a=b := Prod.ext R R
  have eC : ContinuousAt E.symm a := E.symm.continuousOn.continuousAt (E.open_target.mem_nhds aE)
  have fC : ContinuousAt F.symm b := F.symm.continuousOn.continuousAt (F.open_target.mem_nhds bF)
  have fC' : ContinuousAt (F.symm∘d') a := by
    apply ContinuousAt.comp
    · rw [d'0]
      exact fC
    · exact d'C
  let T (d : GeodesicState) : GeodesicState := (r d.1,fderiv ℝ r d.1 (E.symm d).2)
  have T0 : T a=(f x,0) := by
    change (r (e x),fderiv ℝ r (e x) (E.symm a).2)=(f x,0)
    rw [R,az,map_zero]
  have rD : ContinuousAt ((fderiv ℝ r)∘(Prod.fst : GeodesicState→SpaceTimeModel)) a := by
    apply ContinuousAt.comp
    · exact (rS.fderiv_right (m:=0) (by simp)).continuousAt
    · exact cf
  have EC : ContinuousAt ((Prod.snd : GeodesicState→SpaceTimeModel)∘E.symm) a := by
    apply ContinuousAt.comp
    · exact continuous_snd.continuousAt
    · exact eC
  have TC : ContinuousAt T a := r₁.prodMk (rD.clm_apply EC)
  have aZ : ∀ᶠ d in 𝓝 a,d.1∈e.target∧d.2∈e.target :=
    ((isOpen_extChartAt_target p).prod (isOpen_extChartAt_target p)).eventually_mem ⟨ez,ez⟩
  have eY : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ez)
  have fY : ∀ᶠ w in 𝓝 (e x),e.symm w∈f.source := by
    have L' : f.source∈𝓝 (e.symm (e x)) := by
      rw [e.left_inv P]
      exact (isOpen_extChartAt_source q).mem_nhds Q
    exact eY.tendsto.eventually L'
  have Eroom : ∀ᶠ d in 𝓝 a,d∈E.target∧E.symm d∈A.domain := by
    refine ((E.open_target).eventually_mem aE).and (eC.tendsto.eventually ?_)
    rw [az]
    exact A.domain_open.eventually_mem ad
  have Froom : ∀ᶠ d in 𝓝 a,d' d∈F.target∧F.symm (d' d)∈B.domain := by
    have F₁ : F.target∈𝓝 (d' a) := by rw [d'0]; exact F.open_target.mem_nhds bF
    have F₂ : B.domain∈𝓝 ((F.symm∘d') a) := by
      change B.domain∈𝓝 (F.symm (d' a))
      rw [d'0,bz]
      exact B.domain_open.mem_nhds bd
    exact (d'C.tendsto.eventually F₁).and (fC'.tendsto.eventually F₂)
  have inv0 : (f x,0)∈F.source := by rw [←bz]; exact F.map_target bF
  have Troom : ∀ᶠ d in 𝓝 a,T d∈B.domain∩F.source := by
    refine TC.tendsto.eventually ?_
    rw [T0]
    exact (B.domain_open.inter F.open_source).eventually_mem ⟨bd,inv0⟩
  filter_upwards [aZ,cf.tendsto.eventually fY,
    cs.tendsto.eventually fY,Eroom,Froom,Troom] with d Z Y Y' DE DF DT
  let y := e.symm d.1
  let u := (E.symm d).2
  let v := (F.symm (d' d)).2
  have ey : e y=d.1 := e.right_inv Z.1
  have fy : f y=r d.1 := (base d.1 Z.1).symm
  have fz : f (e.symm d.2)=r d.2 := (base d.2 Z.2).symm
  have Eback := E.right_inv DE.1
  have Fback := F.right_inv DF.1
  rw [Er] at Eback
  rw [Fr] at Fback
  have Eback' : ((E.symm d).1,A.exp (E.symm d))=(d.1,d.2) := Eback
  have Fback' : ((F.symm (d' d)).1,B.exp (F.symm (d' d)))=(r d.1,r d.2) := Fback
  have EA : E.symm d=(e y,u) := Prod.ext ((Prod.mk.inj Eback').1.trans ey.symm) rfl
  have FB : F.symm (d' d)=(f y,v) := Prod.ext ((Prod.mk.inj Fback').1.trans fy.symm) rfl
  have ET : T d=(f y,H.actualS1NativeChartTangentEquiv (e.map_target Z.1) Y u) := by
    apply Prod.ext
    · exact fy.symm
    · change fderiv ℝ r d.1 u = fderiv ℝ r (e y) u
      rw [ey]
  rw [EA] at DE Eback
  rw [FB] at DF Fback
  rw [ET] at DT
  have endpoint : e.symm (A.exp (e y,u))=f.symm (B.exp (f y,v)) := by
    have X : A.exp (e y,u)=d.2 := by rw [←EA]; exact (Prod.mk.inj Eback').2
    have W : B.exp (f y,v)=r d.2 := by rw [←FB]; exact (Prod.mk.inj Fback').2
    rw [X,W,←fz,f.left_inv Y']
  exact (H.actualS1_same_small_inward_exponential_log_is_one_covariant_physical_displacement V O Oo KT VS
    p q y (e.map_target Z.1) Y A B AP BQ F Fr u v DE.2 DT.1 DF.2 DT.2
    (by rw [←FB]; exact F.map_target DF.1) endpoint).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_near_a_common_physical_zero_pair_native_log_rooms_choose_one_true_tangent
