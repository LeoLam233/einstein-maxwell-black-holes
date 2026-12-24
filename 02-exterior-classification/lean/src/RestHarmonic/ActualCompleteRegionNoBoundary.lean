import GEODESIC_ACTUAL_NORMAL_BOX
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

/-! The short first-escape argument in C30R L4110--4115.
Compare the complete interior geodesic to the ambient true normal
box arc on each prefix that stays in the actual chart. A least
chart escape would coincide with an interior point of the chart.
No causal or timelike restriction is made. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_complete_arc_cannot_escape_written_chart
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (U : Set X) (Uo : IsOpen U) (a b : ℝ→X)
    (ac : ContinuousOn a (Icc 0 1)) (bc : Continuous b)
    (aU : MapsTo a (Icc 0 1) U) (b0 : b 0∈U)
    (uniq : ∀ t∈Icc (0:ℝ) 1,MapsTo b (Icc 0 t) U→EqOn a b (Icc 0 t)) :
    EqOn a b (Icc 0 1) := by
  have B : MapsTo b (Icc (0:ℝ) 1) U := by
    by_contra no
    let D := Icc (0:ℝ) 1 ∩ b ⁻¹' Uᶜ
    have DD : IsCompact D := isCompact_Icc.inter_right (Uo.isClosed_compl.preimage bc)
    have D0 : D.Nonempty := by
      by_contra Dne
      apply no
      intro t ht
      by_contra bN
      exact Dne ⟨t,ht,bN⟩
    obtain ⟨s,hs,smin⟩ := DD.exists_isMinOn (f:=id) D0 continuous_id.continuousOn
    have hS : s∈Icc (0:ℝ) 1 := hs.1
    have h0 : 0<s := by
      by_contra! h
      have z : s=0 := le_antisymm h hS.1
      exact hs.2 (z.symm ▸ b0)
    have pre : ∀ t∈Ico (0:ℝ) s,b t∈U := by
      intro t ht
      by_contra n
      have xD : t∈D := ⟨⟨ht.1,ht.2.le.trans hS.2⟩,n⟩
      exact (not_le_of_gt ht.2) (smin xD)
    have E (t : ℝ) (ht : t∈Ico (0:ℝ) s) : a t=b t :=
      uniq t ⟨ht.1,ht.2.le.trans hS.2⟩
        (fun v hv=> pre v ⟨hv.1,hv.2.trans_lt ht.2⟩) ⟨ht.1,le_rfl⟩
    have sD : s∈closure (Ico (0:ℝ) s) := by
      rw [closure_Ico h0.ne]
      exact ⟨h0.le,le_rfl⟩
    let _ : NeBot (𝓝[Ico (0:ℝ) s] s) := mem_closure_iff_nhdsWithin_neBot.mp sD
    have A₀ : Tendsto a (𝓝[Ico (0:ℝ) s] s) (𝓝 (a s)) :=
      ((ac s hS).mono (fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩)).tendsto
    have B₀ : Tendsto b (𝓝[Ico (0:ℝ) s] s) (𝓝 (b s)) := (bc.continuousAt (x:=s)).continuousWithinAt.tendsto
    have EV : ∀ᶠ t in 𝓝[Ico (0:ℝ) s] s,t∈Ico (0:ℝ) s := self_mem_nhdsWithin
    have eq : a=ᶠ[𝓝[Ico (0:ℝ) s] s] b := EV.mono E
    have S := tendsto_nhds_unique (A₀.congr' eq) B₀
    exact hs.2 (S ▸ aU hS)
  exact uniq 1 ⟨zero_le_one,le_rfl⟩ B

theorem rest_mass_actual_normal_box_limit_of_complete_region
    {X : Type*} [TopologicalSpace X] [T2Space X] (E : Set X)
    (p : X) (hp : p∈closure E) (e : OpenPartialHomeomorph X SpaceTimeModel)
    (ps : p∈e.source) (G : Cov2) (hG : RegularSpray G e.target)
    (A : ActualChartIVP G e.target (e p))
    (extend : ∀ x∈E∩e.source,∀ v : SpaceTimeModel,∃ b : ℝ→X,∃ d : ℝ→GeodesicState,
      Continuous b ∧ b 0=x ∧ d 0=(e x,v) ∧ MapsTo b (Icc 0 1) E ∧
      (∀ t,b t∈e.source→ (d t).1=e (b t)) ∧
      ∀ t∈Icc (0:ℝ) 1,MapsTo b (Icc 0 t) e.source→TrueGeodesicArc G e.target d (Icc 0 t)) :
    p∈E := by
  obtain ⟨box⟩ := A.normalBox_exists
  have atE : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds ps)
  let _ : NeBot (𝓝[E] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have NE : ∀ᶠ x in 𝓝[E] p,x∈e.source ∧ e x∈Metric.ball (e p) box.r ∧ x∈E := by
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds ps),
      nhdsWithin_le_nhds (atE.eventually (Metric.ball_mem_nhds (e p) box.r_pos)), self_mem_nhdsWithin]
      with x h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨x,xs,xb,xE⟩ := NE.exists
  let v := box.log (e x) (e p)
  let c := A.unitArc (e x,v)
  have yc := box.geodesic_to xb (Metric.mem_ball_self box.r_pos)
  have c0 : c 0=(e x,v) := yc.1
  have c1 : (c 1).1=e p := yc.2.1
  have arc : TrueGeodesicArc G e.target c (Icc (-1) 1) := yc.2.2
  let a := fun t=>e.symm (c t).1
  have cT : MapsTo (fun t=>(c t).1) (Icc (0:ℝ) 1) e.target := fun t ht=>
    (arc t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩).1
  have ac' : ContinuousOn c (Icc (0:ℝ) 1) := fun t ht=>
    (arc t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩).2.continuousAt.continuousWithinAt
  have ac : ContinuousOn a (Icc (0:ℝ) 1) := e.symm.continuousOn.comp ac'.fst cT
  have au : MapsTo a (Icc (0:ℝ) 1) e.source := fun t ht=>e.map_target (cT ht)
  obtain ⟨b,d,bc,b0,d0,bE,dR,dArc⟩ := extend x ⟨xE,xs⟩ v
  have bS : b 0∈e.source := b0.symm ▸ xs
  have U := rest_mass_actual_complete_arc_cannot_escape_written_chart e.source e.open_source a b ac bc au bS
    (fun t ht bU=>by
      have cArc : TrueGeodesicArc G e.target c (Icc 0 t) := fun s hs=>
        arc s ⟨(by norm_num : (-1:ℝ)≤0).trans hs.1,hs.2.trans ht.2⟩
      have Eq := trueGeodesicArc_unique hG cArc (dArc t ht bU) (c0.trans d0.symm)
      intro r hr
      change e.symm (c r).1=b r
      rw [Eq hr,dR r (bU hr),e.left_inv (bU hr)])
  have a1 : a 1=p := by unfold a; rw [c1,e.left_inv ps]
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  exact a1 ▸ (U one).symm ▸ bE one

#print axioms rest_mass_actual_complete_arc_cannot_escape_written_chart
#print axioms rest_mass_actual_normal_box_limit_of_complete_region
end
end EMClassification.Tod3.RestHarmonic
