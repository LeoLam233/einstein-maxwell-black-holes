import TOD2_CORNER_ORIGINAL_COMMON_PERIOD_AND_AFFINE_MULTIPLIER
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! C30R L2205–2216: the transverse coordinate is the actual
distance to the invariant set V, without regularity of that distance
assumed. The flowbox turns every nearby long return into an exact
short-time point on the *same* original orbit. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem original_label_invariant_distance
    {C:Type*} [MetricSpace C] (P:ℝ→C→C) (V:Set C)
    (image:∀ s,P s '' V=V) (iso:∀ s,Isometry (P s)) (s:ℝ) (x:C) :
    Metric.infDist (P s x) V=Metric.infDist x V := by
  calc
    Metric.infDist (P s x) V=Metric.infDist (P s x) (P s '' V) := congrArg (Metric.infDist (P s x)) (image s).symm
    _=Metric.infDist x V := Metric.infDist_image (iso s)

theorem original_label_flowbox_supplies_short_returns
    {C:Type*} [MetricSpace C] (P:ℝ→C→C) (γ:ℝ→C)
    (flowBox:OpenPartialHomeomorph (ℝ×ℝ) C) (t₀:ℝ)
    (u₀:(0,t₀)∈flowBox.source)
    (reads:∀ u∈flowBox.source,flowBox u=P u.1 (γ u.2))
    (zero:∀ x,P 0 x=x)
    (distV:C→ℝ)
    (D:∀ u∈flowBox.source,distV (flowBox u)=u.2)
    (orbitStay:∀ t,distV (P t (γ t₀))=distV (γ t₀)) :
    ∀ᶠ z in 𝓝 (γ t₀),∀ t:ℝ,z=P t (γ t₀)→
      ∃ s:ℝ,|s|≤1 ∧ P s (γ t₀)=z := by
  have read0 : flowBox (0,t₀)=γ t₀ := (reads _ u₀).trans (zero _)
  have tgt : γ t₀∈flowBox.target := read0 ▸ flowBox.map_source u₀
  have inv : flowBox.symm (γ t₀)=(0,t₀) := read0 ▸ flowBox.left_inv u₀
  have d0 : distV (γ t₀)=t₀ := read0 ▸ D _ u₀
  have T : flowBox.target∈𝓝 (γ t₀) := flowBox.open_target.mem_nhds tgt
  have hc : ContinuousAt (fun z=>(flowBox.symm z).1) (γ t₀) :=
    continuous_fst.continuousAt.comp
      ((flowBox.symm.continuousOn (γ t₀) tgt).continuousAt T)
  have h0 : (flowBox.symm (γ t₀)).1=0 := congrArg Prod.fst inv
  have E : ∀ᶠ z in 𝓝 (γ t₀), (flowBox.symm z).1∈Metric.ball (0:ℝ) 1 :=
    hc.eventually (h0.symm ▸ Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
  filter_upwards [T,E] with z hz hE
  intro t ht
  let u := flowBox.symm z
  have us : u∈flowBox.source := flowBox.map_target hz
  have read : flowBox u=z := flowBox.right_inv hz
  have du : u.2=t₀ := by rw [←D _ us,read,ht,orbitStay,d0]
  refine ⟨u.1,?_,?_⟩
  · exact le_of_lt (by simpa [u,Metric.mem_ball,Real.dist_eq] using hE)
  · rw [←du,←reads _ us,read]

theorem original_label_common_period_from_physical_distance_flowbox
    {C:Type*} [MetricSpace C] [CompactSpace C] (P:ℝ→C→C)
    (Padd:∀ u v y,P (u+v) y=P u (P v y)) (zero:∀ y,P 0 y=y)
    (iso:∀ s,Isometry (P s)) (V:Set C) (image:∀ s,P s '' V=V)
    (γ:ℝ→C) (flowBox:OpenPartialHomeomorph (ℝ×ℝ) C) (t₀:ℝ)
    (u₀:(0,t₀)∈flowBox.source)
    (reads:∀ u∈flowBox.source,flowBox u=P u.1 (γ u.2))
    (dγ:∀ u∈flowBox.source,Metric.infDist (γ u.2) V=u.2)
    (J:ℝ→Matrix (Fin 2) (Fin 2) ℝ)
    (square:∀ t,P t (γ t₀)=γ t₀→J t*J t=1)
    (chain:∀ t,P t (γ t₀)=γ t₀→J (t+t)=J t*J t)
    (rigidity:∀ t,P t (γ t₀)=γ t₀→J t=1→∀ z,P t z=z) :
    ∃ T>0,∀ z,P T z=z := by
  apply original_common_positive_label_period_from_stationary_return P Padd iso (γ t₀) 1 _ J
      square chain rigidity
  apply original_label_flowbox_supplies_short_returns P γ flowBox t₀ u₀ reads zero
      (fun x=>Metric.infDist x V) _ _
  · intro u hu
    rw [reads u hu,original_label_invariant_distance P V image iso,dγ _ hu]
  · intro t
    exact original_label_invariant_distance P V image iso t (γ t₀)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_label_invariant_distance
#print axioms EMClassification.WedgeEdge.original_label_flowbox_supplies_short_returns
#print axioms EMClassification.WedgeEdge.original_label_common_period_from_physical_distance_flowbox
