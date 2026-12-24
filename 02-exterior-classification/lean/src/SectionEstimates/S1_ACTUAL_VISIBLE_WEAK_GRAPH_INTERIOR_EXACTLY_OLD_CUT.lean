import TOD4_S1_ACTUAL_ORIGINAL_SIDE_VERTICAL_WEAK_GRAPH_R2
import TOD4_S1_ACTUAL_VISIBLE_NATIVE_ORDER_ONLY_ON_PHYSICAL_INTERVAL

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A visible height strictly between its actual face endpoints
belongs to the old physical cut. Openness of either old-cut side
would contradict the opposite sign on a nearby true vertical. -/
theorem Tod4.actualS1_actual_open_old_sides_force_interior_height_on_same_cut
    {X : Type*} [TopologicalSpace X] (P F C : Set X) (Po : IsOpen P) (Fo : IsOpen F)
    (disj : Disjoint P F) (e : ℝ→X) (l r s : ℝ) (si : s∈Ioo l r)
    (ec : ContinuousOn e (Ioo l r))
    (cover : ∀ x∈Ioo l r,e x∈P∨e x∈F∨e x∈C)
    (below : ∀ x∈Ioo l r,x<s→e x∈P)
    (above : ∀ x∈Ioo l r,s<x→e x∈F) :
    e s∈C := by
  have ec0 : ContinuousAt e s := ec.continuousAt (isOpen_Ioo.mem_nhds si)
  rcases cover s si with A|A|A
  · have near := ec0.tendsto.eventually (Po.mem_nhds A)
    obtain ⟨δ,δ0,J⟩ := Metric.eventually_nhds_iff.mp near
    let ρ := min δ (r-s)
    have ρ0 : 0<ρ := lt_min δ0 (sub_pos.mpr si.2)
    let t := s+ρ/2
    have st : s<t := by dsimp only [t]; linarith only [ρ0]
    have tr : t<r := by
      have B : ρ≤r-s := min_le_right _ _
      dsimp only [t]
      linarith only [ρ0,B]
    have td : dist t s<δ := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr st)]
      have B : ρ≤δ := min_le_left _ _
      dsimp only [t]
      linarith only [ρ0,B]
    exact (Set.disjoint_left.mp disj (J td) (above t ⟨si.1.trans st,tr⟩ st)).elim
  · have near := ec0.tendsto.eventually (Fo.mem_nhds A)
    obtain ⟨δ,δ0,J⟩ := Metric.eventually_nhds_iff.mp near
    let ρ := min δ (s-l)
    have ρ0 : 0<ρ := lt_min δ0 (sub_pos.mpr si.1)
    let t := s-ρ/2
    have ts : t<s := by dsimp only [t]; linarith only [ρ0]
    have lt : l<t := by
      have B : ρ≤s-l := min_le_right _ _
      dsimp only [t]
      linarith only [ρ0,B]
    have td : dist t s<δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ts)]
      have B : ρ≤δ := min_le_left _ _
      dsimp only [t]
      linarith only [ρ0,B]
    exact (Set.disjoint_left.mp disj (below t ⟨lt,ts.trans si.2⟩ ts) (J td)).elim
  · exact A


/-- The original distinguished old cut determines a continuous
graph in any true visible spacelike-boundary slab endowed with
physical future vertical lines. It also covers endpoints where
the original cut leaves the open vertical interval. -/
theorem ClassificationInput.actualS1_visible_physical_weak_graph_has_exact_interior_old_cut_read
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior)
    {X : Type*} [TopologicalSpace X]
    (l r : X→ℝ) (lC : Continuous l) (rC : Continuous r) (lr : ∀ x,l x≤r x)
    (read : ℝ×X→H.outside)
    (readC : ContinuousOn read {y | y.1∈Ioo (l y.2) (r y.2)})
    (vel : ∀ x t,t∈Ioo (l x) (r x)→ read (t,x)∈H.cutComponent a→
      ∀ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
      (read (t,x)).val∈I.U→∃ v,
      HasDerivAt (fun s=>extChartAt STModel I.a (read (s,x)).val) v t ∧
      ChartCausal (coordTensor H.g I.a) (writtenTime H.timeDirection I.a)
        (extChartAt STModel I.a (read (t,x)).val) v) :
    ∃ P F : Set H.outside,IsOpen P ∧ IsOpen F ∧ Disjoint P F ∧
      let w := actualS1VisibleWeakHeight l r
        ({y | y.1∈Ioo (l y.2) (r y.2)} ∩ read ⁻¹' P)
      Continuous w ∧ ∀ x,l x≤w x ∧ w x≤r x ∧
        (∀ t∈Ioo (l x) (r x),(read (t,x)∈H.cutComponent a↔w x=t)) ∧
        (∀ t∈Ioo (l x) (r x),t<w x→ read (t,x)∈P) ∧
        (∀ t∈Ioo (l x) (r x),w x<t→ read (t,x)∈F) := by
  obtain ⟨P,F,Po,Fo,PF,_,_,cov,localSigns⟩ :=
    H.actualS1_old_cut_global_sides_keep_same_future_clocks a A
  let O := {y : ℝ×X | y.1∈Ioo (l y.2) (r y.2)}
  let P' := O∩read ⁻¹' P
  let F' := O∩read ⁻¹' F
  let S' := O∩read ⁻¹' H.cutComponent a
  have Oo : IsOpen O :=
    (isOpen_lt (lC.comp continuous_snd) continuous_fst).inter
      (isOpen_lt continuous_fst (rC.comp continuous_snd))
  have Po' : IsOpen P' := readC.isOpen_inter_preimage Oo Po
  have Fo' : IsOpen F' := readC.isOpen_inter_preimage Oo Fo
  have PF' : Disjoint P' F' := Set.disjoint_left.mpr (fun _ p f=>Set.disjoint_left.mp PF p.2 f.2)
  have cov' : ∀ x t,t∈Ioo (l x) (r x)→(t,x)∈P'∨(t,x)∈F'∨(t,x)∈S' := by
    intro x t T
    have K : read (t,x)∈P∪F∪H.cutComponent a := by rw [cov]; exact mem_univ _
    rcases K with (K|K)|K
    · exact Or.inl ⟨T,K⟩
    · exact Or.inr (Or.inl ⟨T,K⟩)
    · exact Or.inr (Or.inr ⟨T,K⟩)
  have D (x : X) : Continuous (fun t : ℝ=>(t,x)) :=
    continuous_id.prodMk continuous_const
  have cross (x : X) (t : ℝ) (T : t∈Ioo (l x) (r x)) (J : read (t,x)∈H.cutComponent a) :
      (∀ᶠ s in 𝓝[<] t,read (s,x)∈P)∧(∀ᶠ s in 𝓝[>] t,read (s,x)∈F) := by
    have ec : ContinuousOn (fun s=>read (s,x)) (Ioo (l x) (r x)) :=
      readC.comp (D x).continuousOn (fun _ T'=>T')
    exact H.actualS1_old_cut_future_crosses_same_global_open_sides a _ P F rfl
      localSigns _ t (ec.continuousAt (isOpen_Ioo.mem_nhds T)) J (vel x t T J)
  have Z (x : X) :=
    actualS1_visible_vertical_native_order_from_continuousOn P F (H.cutComponent a)
      Po Fo PF cov (fun s=>read (s,x)) (l x) (r x)
      (readC.comp (D x).continuousOn (fun _ T=>T))
      (fun t T J=>(cross x t T J).1) (fun t T J=>(cross x t T J).2)
  have down : ∀ x u t,u∈Ioo (l x) (r x)→t∈Ioo (l x) (r x)→u<t→(t,x)∈P'→(u,x)∈P' :=
    fun x u t U T K J=>⟨U,(Z x).1 u U t T K J.2⟩
  have below : ∀ x t,(t,x)∈S'→∀ u∈Ioo (l x) (r x),u<t→(u,x)∈P' :=
    fun x t T u U K=>⟨U,(Z x).2.1 t T.1 T.2 u U K⟩
  have above : ∀ x t,(t,x)∈S'→∀ u∈Ioo (l x) (r x),t<u→(u,x)∈F' :=
    fun x t T u U K=>⟨U,(Z x).2.2 t T.1 T.2 u U K⟩
  refine ⟨P,F,Po,Fo,PF,actualS1_same_weak_height_is_continuous_by_open_original_sides
    l r lC rC lr P' F' S' Po' Fo' PF' down cov' below above,?_⟩
  intro x
  obtain ⟨L,Q,C,U,V⟩ := actualS1_same_weak_height_reads_original_visible_sides
    l r lr P' F' S' PF' down cov' below above x
  refine ⟨L,Q,fun t T=>⟨fun J=>C t T ⟨T,J⟩,?_⟩,
    fun t T J=>(U t T J).2,fun t T J=>(V t T J).2⟩
  intro J
  subst t
  exact actualS1_actual_open_old_sides_force_interior_height_on_same_cut P F (H.cutComponent a)
    Po Fo PF (fun s=>read (s,x)) _ _ _ T
    (readC.comp (D x).continuousOn (fun _ K=>K))
    (fun s S=>by
      have E : read (s,x)∈P∪F∪H.cutComponent a := by rw [cov]; exact mem_univ _
      rcases E with (E|E)|E
      · exact Or.inl E
      · exact Or.inr (Or.inl E)
      · exact Or.inr (Or.inr E))
    (fun s S Z=>(U s S Z).2) (fun s S Z=>(V s S Z).2)

end
end EMClassification
#print axioms EMClassification.Tod4.actualS1_actual_open_old_sides_force_interior_height_on_same_cut
#print axioms EMClassification.ClassificationInput.actualS1_visible_physical_weak_graph_has_exact_interior_old_cut_read