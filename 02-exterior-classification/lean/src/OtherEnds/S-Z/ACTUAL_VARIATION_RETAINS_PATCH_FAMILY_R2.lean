import GEODESIC_ACTUAL_SHORTCUT_R3
open Set Function Filter
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {x y : actualPathClassCover x₀} {L : H.NormalLeg x₀ x y}
  {X Y W Z : SpaceTimeModel} {u : ℝ → SpaceTimeModel} {c d : ℝ → actualPathClassCover x₀}

/-- Keep the actual timelike variation, not only an existential causal
shortcut. Its position tends to the same leg jointly in both parameters,
so the original spacelike patch sees its crossing. -/
theorem Trial.other_end_shortcut_retains_true_written_family
    (h : L.Trial X Y u) (hn : L.world = 0)
    (hc : H.CoverJet2 x₀ x X W c) (hd : H.CoverJet2 x₀ y Y Z d)
    (hI : H.g (H.coverPoint x₀ y) L.k1 Z <
      H.g (H.coverPoint x₀ x) L.k0 W + L.gain u) :
    ∃ (a : ℝ → SpaceTimeModel) (f g : ℝ → ℝ → SpaceTimeModel),
      SecondFamily L.path u a f (waveDot u a (fun s => 1-s) id
        (remJet (L.D.coord ∘ c) (L.path 0) (u 0) (a 0))
        (remJet (L.D.coord ∘ d) (L.path 1) (u 1) (a 1))) ∧
      (∀ e, f e 0 = L.D.coord (c e) ∧ f e 1 = L.D.coord (d e)) ∧
      (∀ e t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (f e) (g e t) t) ∧
      ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1,
        f e t ∈ L.D.O ∧ ChartTimelike L.D.G L.D.V (f e t) (g e t) := by
  obtain ⟨a₀,h₀,e₀⟩ := h.start_read hc
  obtain ⟨a₁,h₁,e₁⟩ := h.end_read hd
  rw [←e₁,←e₀] at hI
  obtain ⟨a,ha,ha₀,ha₁,hneg⟩ := h.negative_second hn a₀ a₁ hI
  let l := remJet (L.D.coord ∘ c) (L.path 0) (u 0) (a 0)
  let r := remJet (L.D.coord ∘ d) (L.path 1) (u 1) (a 1)
  have hl : FlatJet l := by
    rw [show l = remJet (L.D.coord ∘ c) (L.path 0) (u 0) a₀ by dsimp only [l]; rw [ha₀]]
    exact remJet_flat h₀ (x:=L.path 0) ((congrArg L.D.coord hc.val).trans L.path_zero.symm)
  have hr : FlatJet r := by
    rw [show r = remJet (L.D.coord ∘ d) (L.path 1) (u 1) a₁ by dsimp only [r]; rw [ha₁]]
    exact remJet_flat h₁ (x:=L.path 1) ((congrArg L.D.coord hd.val).trans L.path_one.symm)
  let f := wave L.path u a (fun s => 1-s) id l r
  let g := wave L.vel (_root_.deriv u) (_root_.deriv a) (fun _ => -1) (fun _ => 1) l r
  have hx := wave_family hl hr L.path_cont h.c1.cont ha.cont
    (show Continuous (fun s : ℝ => 1-s) by fun_prop) continuous_id
  have hv := wave_family hl hr L.vel_cont h.c1.dcont ha.dcont
    (show Continuous (fun _ : ℝ => (-1:ℝ)) from continuous_const)
    (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const)
  refine ⟨a,f,g,hx,fun e => ⟨?_,?_⟩,fun e t ht => ?_,h.timelike hn hx hv hneg⟩
  · rw [show f e 0 = _ from wave_interval_zero L.path u a l r e]
    simp only [l,remJet,Pi.sub_apply,comp_apply]
    abel
  · rw [show f e 1 = _ from wave_interval_one L.path u a l r e]
    simp only [r,remJet,Pi.sub_apply,comp_apply]
    abel
  · exact wave_interval_deriv l r e t (k:=L.vel) (L.arc_true.position_jet ht)
      (h.c1.diff t ht) (ha.diff t ht)

end ClassificationInput.NormalLeg
end
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.other_end_shortcut_retains_true_written_family

