import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_BL_OPEN_REGION_SAME_PHYSICAL_CHART_R3
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The canonical published model's five slots are the genuine
differentials of the same stationary time, radial value and three
embedded sphere coordinates. They agree with all original native slots. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1980000
local notation "E" => SpaceTimeModel
local notation "SkyModel" => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))
local notation "RSky" => RModel.prod SkyModel

def actualPublishedKNSlotObservations : Fin 5→KNCarrier→ℝ :=
  fun i=>Fin.cases Prod.fst (fun j=>Fin.cases (fun x=>x.2.1)
    (fun a x=>x.2.2.val a) j) i

theorem kn_actual_published_five_observations_own_exact_KNslots
    (y:KNCarrier) (w:TangentSpace KNLocalModel y) :
    (KNslots y w).1=mfderiv KNLocalModel RModel (actualPublishedKNSlotObservations 0) y w ∧
      (KNslots y w).2.1=mfderiv KNLocalModel RModel (actualPublishedKNSlotObservations 1) y w ∧
      ∀i:Ix3,(KNslots y w).2.2 i=mfderiv KNLocalModel RModel
        (actualPublishedKNSlotObservations i.succ.succ) y w := by
  let _ : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp⟩
  let s:KNCarrier→ℝ×KNsky:=Prod.snd
  let n:ℝ×KNsky→KNsky:=Prod.snd
  constructor
  · change w.1=mfderiv KNLocalModel RModel (Prod.fst:KNCarrier→ℝ) y w
    rw [mfderiv_fst]
    rfl
  constructor
  · change w.2.1=mfderiv KNLocalModel RModel ((Prod.fst:ℝ×KNsky→ℝ) ∘ s) y w
    have A:MDifferentiableAt KNLocalModel RSky s y:=mdifferentiableAt_snd
    have B:MDifferentiableAt RSky RModel (Prod.fst:ℝ×KNsky→ℝ) (s y):=mdifferentiableAt_fst
    rw [mfderiv_comp_apply y B A,mfderiv_fst,mfderiv_snd]
    rfl
  intro i
  let b:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj i
  let v:KNsky→SpaceModel:=Subtype.val
  have P : MDifferentiableAt SkyModel CutModel v (n (s y)):=
    (contMDiff_coe_sphere : ContMDiff SkyModel CutModel ∞ v).contMDiffAt.mdifferentiableAt (by simp)
  have B : MDifferentiableAt CutModel RModel b (v (n (s y))):=
    mdifferentiableAt_iff_differentiableAt.mpr b.differentiableAt
  have N : MDifferentiableAt RSky SkyModel n (s y):=mdifferentiableAt_snd
  have S : MDifferentiableAt KNLocalModel RSky s y:=mdifferentiableAt_snd
  change b (mfderiv SkyModel CutModel v (n (s y)) w.2.2)=
    mfderiv KNLocalModel RModel ((b:SpaceModel→ℝ) ∘ (v ∘ (n ∘ s))) y w
  rw [mfderiv_comp_apply y B (P.comp y (N.comp y S)),
    mfderiv_comp_apply y P (N.comp y S),mfderiv_comp_apply y N S]
  have t : (mfderiv KNLocalModel RSky s y w : ℝ×EuclideanSpace ℝ (Fin 2))=w.2:=by rw [mfderiv_snd];rfl
  have a : mfderiv RSky SkyModel n (s y) w.2=w.2.2:=by rw [mfderiv_snd];rfl
  have c : (mfderiv CutModel RModel (b:SpaceModel→ℝ) (v (n (s y))))=b:=by
    rw [mfderiv_eq_fderiv,b.fderiv]
  rw [t,a]
  change b (mfderiv SkyModel CutModel v (n (s y)) w.2.2)=
    mfderiv CutModel RModel (b:SpaceModel→ℝ) (v (n (s y)))
      (mfderiv SkyModel CutModel v (n (s y)) w.2.2)
  exact congrArg (fun K:SpaceModel→L[ℝ]ℝ=>K (mfderiv SkyModel CutModel v (n (s y)) w.2.2)) c.symm

theorem kn_actual_published_BL_read_consumes_original_native_five_slots (P:KNParameters) :
    let K:=P.toPhysicalConverse
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier K):=knActualExteriorProductCharts K
    let _ : ChartedSpace E (KNExteriorCarrier K):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=fun x:KNExteriorCarrier K=>(knActualPublishedBLRead P x).val
    ∀(x:KNExteriorCarrier K) (u:E),
      let V:=knActualNativeBLVelocity K x u
      KNslots (f x) (mfderiv STModel KNLocalModel f x u)=(V.1.1,V.1.2,V.2) := by
  intro K
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier K):=knActualExteriorProductCharts K
  let _ : ChartedSpace E (KNExteriorCarrier K):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=fun x:KNExteriorCarrier K=>(knActualPublishedBLRead P x).val
  change ∀(x:KNExteriorCarrier K) (u:E),_
  intro x u V
  let _ : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp⟩
  let D:=knActualPublishedKNOpen P
  have F : ContMDiff STModel KNLocalModel ∞ f:=
    (contMDiff_subtype_val (I:=KNLocalModel) (U:=D)).comp
      (kn_actual_published_open_read_are_smooth_actual_inverse P).1
  have t : ContMDiff KNLocalModel RModel ∞ (fun y:KNCarrier=>y.1):=contMDiff_fst
  have r : ContMDiff KNLocalModel RModel ∞ (fun y:KNCarrier=>y.2.1):=contMDiff_fst.comp contMDiff_snd
  have n : ContMDiff KNLocalModel CutModel ∞ (fun y:KNCarrier=>y.2.2.val):=
    (contMDiff_coe_sphere : ContMDiff SkyModel CutModel ∞ (Subtype.val:KNsky→SpaceModel)).comp
      (contMDiff_snd.comp contMDiff_snd)
  have A (i:Fin 5):ContMDiff KNLocalModel RModel ∞ (actualPublishedKNSlotObservations i):=by
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun a=>?_) j) i
    · exact t
    · exact r
    · let b:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj a
      exact b.contDiff.contMDiff.comp n
  have M (i:Fin 5): actualPublishedKNSlotObservations i ∘ f=knExteriorGenuineObservations K i:=by
    funext z
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun _=>?_) j) i <;> rfl
  have C (i:Fin 5):mfderiv KNLocalModel RModel (actualPublishedKNSlotObservations i) (f x)
      (mfderiv STModel KNLocalModel f x u)=mfderiv STModel RModel (knExteriorGenuineObservations K i) x u:=by
    have J:=mfderiv_comp_apply x ((A i).contMDiffAt.mdifferentiableAt (by simp))
      (F.contMDiffAt.mdifferentiableAt (by simp)) u
    rw [M] at J
    exact J.symm
  obtain ⟨t₀,r₀,n₀⟩:=kn_actual_published_five_observations_own_exact_KNslots
    (f x) (mfderiv STModel KNLocalModel f x u)
  exact Prod.ext (t₀.trans (C 0)) (Prod.ext (r₀.trans (C 1)) (funext (fun i=>(n₀ i).trans (C i.succ.succ))))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_published_five_observations_own_exact_KNslots
#print axioms EMClassification.KNConverse.kn_actual_published_BL_read_consumes_original_native_five_slots
