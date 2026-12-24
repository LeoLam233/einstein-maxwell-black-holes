import TOD4_TOD5_S1_ACTUAL_VISIBLE_WEAK_GRAPH_INTERIOR_EXACTLY_OLD_CUT

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- One pair of cooriented old-cut sides is retained while
changing the actual vertical chart. This prevents re-choosing
the two sides around the same physical boundary event. -/
structure ActualS1RetainedOriginalSides
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) where
  past : Set H.outside
  future : Set H.outside
  past_open : IsOpen past
  future_open : IsOpen future
  disjoint : Disjoint past future
  past_cut : Disjoint past (H.cutComponent a)
  future_cut : Disjoint future (H.cutComponent a)
  cover : past∪future∪H.cutComponent a=univ
  clocks : ∀ x : H.cutComponent a,∃ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
    x.val.val∈I.U ∧ ∀ᶠ y in 𝓝 x.val,y.val∈I.U ∧ (y∈H.cutComponent a↔I.clock y.val=0) ∧
      (y∈past↔I.clock y.val<0) ∧ (y∈future↔0<I.clock y.val)

theorem ClassificationInput.actualS1_choose_retained_native_old_cut_sides
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (A : a∈H.cutInExterior) :
    Nonempty (ActualS1RetainedOriginalSides H a) := by
  obtain ⟨P,F,Po,Fo,D,PC,FC,K,R⟩ := H.actualS1_old_cut_global_sides_keep_same_future_clocks a A
  exact ⟨⟨P,F,Po,Fo,D,PC,FC,K,R⟩⟩

/-- The genuine weak height of any actual visible vertical window
is read using the retained pair, not two new topological choices. -/
theorem ClassificationInput.actualS1_visible_physical_weak_graph_reads_one_retained_original_pair_of_sides
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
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
    let w := actualS1VisibleWeakHeight l r
      ({y | y.1∈Ioo (l y.2) (r y.2)} ∩ read ⁻¹' S0.past)
    Continuous w ∧ ∀ x,l x≤w x ∧ w x≤r x ∧
        (∀ t∈Ioo (l x) (r x),(read (t,x)∈H.cutComponent a↔w x=t)) ∧
        (∀ t∈Ioo (l x) (r x),t<w x→ read (t,x)∈S0.past) ∧
        (∀ t∈Ioo (l x) (r x),w x<t→ read (t,x)∈S0.future) := by
  let P := S0.past
  let F := S0.future
  have Po : IsOpen P := S0.past_open
  have Fo : IsOpen F := S0.future_open
  have PF : Disjoint P F := S0.disjoint
  have cov : P∪F∪H.cutComponent a=univ := S0.cover
  have localSigns := S0.clocks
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
  refine ⟨actualS1_same_weak_height_is_continuous_by_open_original_sides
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
#print axioms EMClassification.ClassificationInput.actualS1_choose_retained_native_old_cut_sides
#print axioms EMClassification.ClassificationInput.actualS1_visible_physical_weak_graph_reads_one_retained_original_pair_of_sides
