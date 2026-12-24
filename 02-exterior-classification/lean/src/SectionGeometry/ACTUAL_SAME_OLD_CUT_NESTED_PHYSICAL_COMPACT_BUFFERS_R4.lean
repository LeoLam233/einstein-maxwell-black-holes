import TOD4_S1_ACTUAL_OLD_CUT_TRUE_COMPACT_NEIGHBORHOOD_WITHIN_OPEN_R3
import TOD6_HORIZON_ACTUAL_ONE_SIDED_PHASE_TAIL_COMPACT

open Set Filter Function Metric TopologicalSpace
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- One actual compact observation embedding gives nested compact
physical buffers with exactly the old cut's compact piece as their
intersection. The buffers are neighborhoods in the ambient, not
merely neighborhoods in the observation image. -/
theorem actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    {M Y : Type*} [TopologicalSpace M] [T2Space M] [MetricSpace Y]
    (K P : Set M) (Kc : IsCompact K) (Pc : IsCompact P) (KP : K⊆interior P)
    (F : M→Y) (FC : ContinuousOn F P) (FJ : InjOn F P) :
    ∃ Z : ℕ→Set M,Antitone Z ∧
      (∀ n,IsCompact (Z n) ∧ K⊆interior (Z n) ∧ Z n⊆P) ∧ (⋂ n,Z n)=K ∧
      ∀ O : Set M,IsOpen O→K⊆O→∃ n,Z n⊆O := by
  let ρ := fun n : ℕ=>1/((n:ℝ)+1)
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ρ0 (n : ℕ) : 0<ρ n := by dsimp only [ρ]; positivity
  have ρM : Antitone ρ := by
    intro a b h
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show a+1≤b+1 by omega))
  let Z := fun n=>{p∈P | ∃ q∈K,dist (F p) (F q)≤ρ n}
  have ZM : Antitone Z := fun i j hij x X=>by
    obtain ⟨p,⟨q,Q,H⟩⟩ := X
    exact ⟨p,⟨q,Q,H.trans (ρM hij)⟩⟩
  have πK : K⊆P := KP.trans interior_subset
  have ZC (n : ℕ) : IsCompact (Z n) := by
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp Pc
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
    let E := {z : P×K | dist (F z.1.val) (F z.2.val)≤ρ n}
    have P₀ : Continuous (fun z : P=>F z.val) := continuousOn_iff_continuous_domRestrict.mp FC
    have K₀ : Continuous (fun z : K=>F z.val) := continuousOn_iff_continuous_domRestrict.mp (FC.mono πK)
    have EC : IsCompact E := (isClosed_le ((P₀.comp continuous_fst).dist (K₀.comp continuous_snd))
      continuous_const).isCompact
    have eq : Z n=(fun z : P×K=>z.1.val) '' E := by
      ext x
      constructor
      · rintro ⟨P,⟨y,Y,L⟩⟩
        exact ⟨(⟨x,P⟩,⟨y,Y⟩),L,rfl⟩
      · rintro ⟨⟨p,q⟩,L,rfl⟩
        exact ⟨p.property,⟨q.val,q.property,L⟩⟩
    rw [eq]
    exact EC.image (continuous_subtype_val.comp continuous_fst)
  have nK (n : ℕ) : K⊆interior (Z n) := by
    intro x X
    have A := isOpen_interior.mem_nhds (KP X)
    have F0 : ContinuousAt F x := (FC x (πK X)).continuousAt (mem_of_superset A interior_subset)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [A,F0.eventually (ball_mem_nhds _ (ρ0 n))] with y Y B
    exact ⟨interior_subset Y,⟨x,X,(mem_ball.mp B).le⟩⟩
  have all : (⋂ n,Z n)=K := by
    apply Set.Subset.antisymm ?_ (fun x X=>mem_iInter.mpr fun n=>interior_subset (nK n X))
    intro x X
    have xP : x∈P := (mem_iInter.mp X 0).1
    have H : F x∈closure (F '' K) := by
      apply Metric.mem_closure_iff.mpr
      intro ε E
      obtain ⟨n,nE⟩ := (hρ.eventually (Iio_mem_nhds E)).exists
      obtain ⟨y,Y,D⟩ := (mem_iInter.mp X n).2
      exact ⟨F y,⟨y,Y,rfl⟩,D.trans_lt nE⟩
    rw [(Kc.image_of_continuousOn (FC.mono πK)).isClosed.closure_eq] at H
    obtain ⟨y,Y,Q⟩ := H
    exact (FJ (πK Y) xP Q) ▸ Y
  refine ⟨Z,ZM,fun n=>⟨ZC n,nK n,fun x X=>X.1⟩,all,fun O Oo KO=>?_⟩
  by_contra! H
  let W := fun n=>Z n∩Oᶜ
  have Wn (n : ℕ) : (W n).Nonempty := by
    obtain ⟨x,X,Y⟩ := Set.not_subset.mp (H n)
    exact ⟨x,X,Y⟩
  have Wc (n : ℕ) : IsCompact (W n) := (ZC n).inter_right Oo.isClosed_compl
  have Wcl (n : ℕ) : IsClosed (W n) := (Wc n).isClosed
  have WK : Directed (· ⊇ ·) W := fun a b=>
    ⟨max a b,fun x X=>⟨ZM (le_max_left _ _) X.1,X.2⟩,fun x X=>⟨ZM (le_max_right _ _) X.1,X.2⟩⟩
  obtain ⟨x,X⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed W WK Wn Wc Wcl
  have XZ : x∈⋂ n,Z n := mem_iInter.mpr fun n=>(mem_iInter.mp X n).1
  rw [all] at XZ
  exact (mem_iInter.mp X 0).2 (KO XZ)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_old_cut_has_nested_compact_native_observation_buffers
