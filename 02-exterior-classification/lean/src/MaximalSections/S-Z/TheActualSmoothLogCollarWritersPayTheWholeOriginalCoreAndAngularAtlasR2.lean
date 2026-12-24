import C30RTod5ActualProductRimsR4

namespace EMClassification.Tod4
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section

/-- From the physical quotient read/write germs and the intrinsic angular
read/write germs themselves and the actual smooth change from depth to cut gap,
construct the relative smoothness on each actual overlap of the unchanged core charts and the genuine logarithmic rim charts.
In particular, no independent transition map or overlap pricing is chosen. -/
theorem c30rTod5_true_smooth_log_collar_writers_and_angular_charts_pay_every_actual_core_rim_overlap
    {Q I E : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,ChartedSpace E (Y i)] {J : I→Type*}
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (θ : ∀ i,J i→OpenPartialHomeomorph (Y i) E)
    (radial : I→OpenPartialHomeomorph ℝ ℝ)
    (f : Q→OpenPartialHomeomorph Q (ℝ×E))
    (eS : ∀ i,ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ (e i) (e i).source)
    (eI : ∀ i,ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (e i).symm (e i).target)
    (θS : ∀ i j,ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (θ i j) (θ i j).source)
    (θI : ∀ i j,ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (θ i j).symm (θ i j).target)
    (rS : ∀ i,ContDiffOn ℝ ∞ (radial i) (radial i).source)
    (rI : ∀ i,ContDiffOn ℝ ∞ (radial i).symm (radial i).target)
    (fS : ∀ q,ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ (f q) (f q).source)
    (fI : ∀ q,ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (f q).symm (f q).target) :
    (∀ i (j k : J i),ContDiffOn ℝ ∞ ((θ i k)∘(θ i j).symm)
      {z | z∈(θ i j).target ∧ (θ i j).symm z∈(θ i k).source}) ∧
    (let g : (Q⊕(Σ i,J i))→OpenPartialHomeomorph Q (ℝ×E) :=
      fun j=>j.elim f (c30rTod5PhysicalRimChart e radial θ)
      ∀ j k,ContDiffOn ℝ ∞ ((g k)∘(g j).symm)
        {z | z∈(g j).target ∧ (g j).symm z∈(g k).source}) := by
  constructor
  · intro i j k
    let U : Set E := {z | z∈(θ i j).target ∧ (θ i j).symm z∈(θ i k).source}
    have v : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ ((θ i j).symm) U :=
      (θI i j).mono (fun _ Z=>Z.1)
    have u : MapsTo (θ i j).symm U (θ i k).source := fun _ Z=>Z.2
    exact contMDiffOn_iff_contDiffOn.mp ((θS i k).comp v u)
  · intro g
    have rwReal (i : I) : ContMDiffOn RModel RModel ∞ (radial i) (radial i).source :=
      contMDiffOn_iff_contDiffOn.mpr (rS i)
    have iwReal (i : I) : ContMDiffOn RModel RModel ∞ (radial i).symm (radial i).target :=
      contMDiffOn_iff_contDiffOn.mpr (rI i)
    have rwChart (j : Q⊕(Σ i,J i)) :
        ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ (g j) (g j).source ∧
        ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (g j).symm (g j).target := by
      cases j with
      | inl q => exact ⟨fS q,fI q⟩
      | inr k =>
        let A := e k.1
        let B := θ k.1 k.2
        let r := radial k.1
        let W := c30rTod5PhysicalRimChart e radial θ k
        change ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ W W.source ∧
          ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ W.symm W.target
        have a : W.source ⊆ A.source := fun _ X=>X.1
        have b : MapsTo A W.source (r.source×ˢ B.source) := fun _ X=>X.2
        have c : W.target ⊆ (r.target×ˢ B.target) := fun _ X=>X.1
        have d : MapsTo (Prod.map r.symm B.symm) W.target A.target := fun _ X=>X.2
        have V₁ : ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞
            ((Prod.map r B)∘A) W.source :=
          ((rwReal k.1).prodMap (θS k.1 k.2)).comp ((eS k.1).mono a) b
        have V₂ : ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞
            (A.symm∘(Prod.map r.symm B.symm)) W.target :=
          (eI k.1).comp (((iwReal k.1).prodMap (θI k.1 k.2)).mono c) d
        exact ⟨V₁,V₂⟩
    intro j k
    let U : Set (ℝ×E) := {z | z∈(g j).target ∧ (g j).symm z∈(g k).source}
    have v : ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (g j).symm U :=
      ((rwChart j).2).mono (fun _ Z=>Z.1)
    have u : MapsTo (g j).symm U (g k).source := fun _ Z=>Z.2
    have h := (rwChart k).1.comp v u
    change ContMDiffOn ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) ∞
      ((g k)∘(g j).symm) U at h
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_true_smooth_log_collar_writers_and_angular_charts_pay_every_actual_core_rim_overlap
