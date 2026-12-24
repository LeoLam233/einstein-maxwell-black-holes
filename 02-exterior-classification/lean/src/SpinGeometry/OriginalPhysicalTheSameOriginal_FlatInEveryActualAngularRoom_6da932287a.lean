import C30RSeatEndsAllEightNativeChargedScreenCoefficientsOfTheActualCountedDegenerateHorizonHaveTheirOwnAngularTensorLawsAtTheZeroSectionOfThatSameSpacetimeGaussianR4
import C30RSeatSpin.OriginalPhysicalTheGenuineTwoAngularEuclideanRoomsHaveTheirActualConstantAffineOverlapGermsR3

/-! Use the verified tensor change of the original charged near-horizon
screen, at its *same* zero section. A family of Euclidean writers locally
isometric to that physical screen is impossible on the original compact
simply connected angular carrier. Only the true original balls are
used, not continuations of the screen coefficients outside them. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "◇" => physicalFlatAngularDot
local notation "e₀" => physicalFlatAngularAxis0
local notation "e₁" => physicalFlatAngularAxis1

universe u v w
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {C : Type w} [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

theorem the_true_original_compact_simply_connected_charged_screen_does_not_admit_locally_euclidean_coordinates_on_all_its_actual_gaussian_balls
    [CompactSpace C] [SimplyConnectedSpace C]
    {H : ClassificationInput (M:=M) (S:=S)} {j : ℝ→ℝ×C→M}
    (A : ∀ i : C,OriginalNativeChargedHorizonRoom H j i)
    (a : C→OpenPartialHomeomorph C Y)
    (own : ∀ i,i∈(a i).source)
    (live : ∀ i x,x∈(a i).source→x∈(chartAt Y i).source ∧ (chartAt Y i) x∈Metric.ball (chartAt Y i i) (A i).d)
    (sm : ∀ i,ContMDiffOn PC PC ∞ (a i) (a i).source)
    (inv : ∀ i,ContMDiffOn PC PC ∞ (a i).symm (a i).target)
    (pay : ∀ i x,x∈(a i).source→∀ v w : Y,
      let y := (chartAt Y i) x
      let J := fderiv ℝ (a i ∘ (chartAt Y i).symm) y
      ◇ (J v) (J w)=chargedTrueScreenG (A i).A (chargedGaussianAngleInjection y) v w) : False := by
  letI : LocallyPathConnectedSpace C := ChartedSpace.locallyPathConnectedSpace Y C
  let O (i k : C) := (a i).target ∩ (a i).symm ⁻¹' (a k).source
  have calcAt (i k : C) (t : Y) (ht : t∈O i k) :
      ContDiffAt ℝ 2 (a k ∘ (a i).symm) t ∧
      let J := fderiv ℝ (a k ∘ (a i).symm) t
      ◇ (J e₀) (J e₀)=1∧◇ (J e₁) (J e₁)=1∧◇ (J e₀) (J e₁)=0 := by
    let x := (a i).symm t
    let q := chartAt Y i
    let r := chartAt Y k
    let y := q x
    let z := r x
    have xs : x∈(a i).source := (a i).map_target ht.1
    have xt : x∈(a k).source := ht.2
    have iy := live i x xs
    have kz := live k x xt
    have eQ : q.symm y=x := q.left_inv iy.1
    have eR : r.symm z=x := r.left_inv kz.1
    have ownA (l : C) (lx : x∈(a l).source) : ContMDiffAt PC PC ∞ (a l) x :=
      ((sm l) x lx).contMDiffAt ((a l).open_source.mem_nhds lx)
    have Bmat : ContMDiffAt PC PC ∞ (a i).symm t :=
      ((inv i) t ht.1).contMDiffAt ((a i).open_target.mem_nhds ht.1)
    have cFull : ContDiffAt ℝ ∞ (a k ∘ (a i).symm) t :=
      contMDiffAt_iff_contDiffAt.mp ((ownA k xt).comp t Bmat)
    let F₁ : Y→Y := a i ∘ q.symm
    let F₂ : Y→Y := a k ∘ r.symm
    let B : Y→Y := q ∘ (a i).symm
    let D : Y→Y := r ∘ (a i).symm
    let P : Y→Y := r ∘ q.symm
    have pz : P y=z := congrArg r eQ
    have by₀ : B t=y := rfl
    have dz₀ : D t=z := rfl
    have qAt : ContMDiffAt PC PC ∞ q x :=
      (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (q.open_source.mem_nhds iy.1)
    have rAt : ContMDiffAt PC PC ∞ r x :=
      (contMDiffOn_chart (I:=PC) (x:=k)).contMDiffAt (r.open_source.mem_nhds kz.1)
    have qBack : ContMDiffAt PC PC ∞ q.symm y :=
      (contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (q.open_target.mem_nhds (q.map_source iy.1))
    have rBack : ContMDiffAt PC PC ∞ r.symm z :=
      (contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (r.open_target.mem_nhds (r.map_source kz.1))
    have ja : ContMDiffAt PC PC ∞ (a i) (q.symm y) := eQ.symm ▸ ownA i xs
    have ka : ContMDiffAt PC PC ∞ (a k) (r.symm z) := eR.symm ▸ ownA k xt
    have cp : ContMDiffAt PC PC ∞ r (q.symm y) := eQ.symm ▸ rAt
    have diff₁ : DifferentiableAt ℝ F₁ y := (contMDiffAt_iff_contDiffAt.mp (ja.comp y qBack)).differentiableAt (by simp)
    have diff₂ : DifferentiableAt ℝ F₂ z := (contMDiffAt_iff_contDiffAt.mp (ka.comp z rBack)).differentiableAt (by simp)
    have bp : DifferentiableAt ℝ B t := (contMDiffAt_iff_contDiffAt.mp (qAt.comp t Bmat)).differentiableAt (by simp)
    have dp : DifferentiableAt ℝ D t := (contMDiffAt_iff_contDiffAt.mp (rAt.comp t Bmat)).differentiableAt (by simp)
    have pp : DifferentiableAt ℝ P y := (contMDiffAt_iff_contDiffAt.mp (cp.comp y qBack)).differentiableAt (by simp)
    have Uq : ∀ᶠ s : Y in 𝓝 t,(a i).symm s∈q.source :=
      ((a i).symm.continuousOn.continuousAt ((a i).open_target.mem_nhds ht.1)).eventually
        (q.open_source.mem_nhds iy.1)
    have Ur : ∀ᶠ s : Y in 𝓝 t,(a i).symm s∈r.source :=
      ((a i).symm.continuousOn.continuousAt ((a i).open_target.mem_nhds ht.1)).eventually
        (r.open_source.mem_nhds kz.1)
    have H₁ : (F₁ ∘ B) =ᶠ[𝓝 t] (id : Y→Y) := by
      filter_upwards [Uq,(a i).open_target.mem_nhds ht.1] with s hq ts
      change a i (q.symm (q ((a i).symm s)))=s
      rw [q.left_inv hq,(a i).right_inv ts]
    have HP : (P ∘ B) =ᶠ[𝓝 t] D := by
      filter_upwards [Uq] with s hq
      change r (q.symm (q ((a i).symm s)))=r ((a i).symm s)
      rw [q.left_inv hq]
    have H₂ : (F₂ ∘ D) =ᶠ[𝓝 t] (a k ∘ (a i).symm) := by
      filter_upwards [Ur] with s hr
      change a k (r.symm (r ((a i).symm s)))=a k ((a i).symm s)
      rw [r.left_inv hr]
    let U := fderiv ℝ B t
    let V := fderiv ℝ F₁ y
    let W := fderiv ℝ F₂ z
    let K := fderiv ℝ P y
    let J := fderiv ℝ (a k ∘ (a i).symm) t
    have EQ₁ : V.comp U=ContinuousLinearMap.id ℝ Y := by
      have d₁ : DifferentiableAt ℝ F₁ (B t) := by rw [by₀]; exact diff₁
      change (fderiv ℝ F₁ (B t)).comp (fderiv ℝ B t)=_
      rw [←fderiv_comp t d₁ bp,H₁.fderiv_eq,fderiv_id]
    have EQP : K.comp U=fderiv ℝ D t := by
      have dP : DifferentiableAt ℝ P (B t) := by rw [by₀]; exact pp
      change (fderiv ℝ P (B t)).comp (fderiv ℝ B t)=_
      rw [←fderiv_comp t dP bp,HP.fderiv_eq]
    have EQ₂ : J=W.comp (K.comp U) := by
      have d₂ : DifferentiableAt ℝ F₂ (D t) := by rw [dz₀]; exact diff₂
      change fderiv ℝ (a k ∘ (a i).symm) t=(fderiv ℝ F₂ (D t)).comp (K.comp U)
      rw [EQP,←H₂.fderiv_eq,fderiv_comp t d₂ dp]
    have tm : chargedGaussianNativeAngularChange i k y=z := pz
    have tb : chargedGaussianNativeAngularChange i k y∈Metric.ball (chartAt Y k k) (A k).d := tm.symm ▸ kz.2
    have tx : (chartAt Y i).symm y∈(chartAt Y k).source := eQ.symm ▸ kz.1
    have gK := (the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself
      A i k y iy.2 tx tb).2.2.1
    have sc (v w : Y) : ◇ (J v) (J w)=◇ v w := by
      have l := pay i x xs (U v) (U w)
      have r' := pay k x xt (K (U v)) (K (U w))
      change ◇ ((V.comp U) v) ((V.comp U) w)=chargedTrueScreenG (A i).A (chargedGaussianAngleInjection y) (U v) (U w) at l
      change ◇ ((W.comp (K.comp U)) v) ((W.comp (K.comp U)) w)=chargedTrueScreenG (A k).A (chargedGaussianAngleInjection z) (K (U v)) (K (U w)) at r'
      rw [EQ₁] at l
      rw [EQ₂]
      have tensor := gK (U v) (U w)
      change chargedTrueScreenG (A i).A (chargedTrueAngularAxisPoint 0 y) (U v) (U w)=
        chargedTrueScreenG (A k).A (chargedTrueAngularAxisPoint 0 (chargedGaussianNativeAngularChange i k y))
          (K (U v)) (K (U w)) at tensor
      rw [tm] at tensor
      simp only [chargedTrueAngularAxisPoint,zero_smul,zero_add] at tensor
      exact r'.trans (tensor.symm.trans l.symm)
    refine ⟨cFull.of_le (by simp),?_⟩
    change ◇ (J e₀) (J e₀)=1∧◇ (J e₁) (J e₁)=1∧◇ (J e₀) (J e₁)=0
    rw [sc,sc,sc]
    norm_num [physicalFlatAngularDot,physicalFlatAngularAxis0,physicalFlatAngularAxis1]
  have sm₂ (i k : C) : ContDiffOn ℝ 2 (a k ∘ (a i).symm) (O i k) :=
    fun t ht=>(calcAt i k t ht).1.contDiffWithinAt
  exact (ActualNativeAngularLocallyAffineChartAtlas.no_actual_compact_simply_connected_angular_carrier_admits_such_flat_local_charts
    (X:=C)) (the_same_physical_flat_euclidean_rooms_supply_the_entire_affine_atlas_without_an_extra_transition a own sm₂
      (fun i k t ht=>(calcAt i k t ht).2))

#print axioms the_true_original_compact_simply_connected_charged_screen_does_not_admit_locally_euclidean_coordinates_on_all_its_actual_gaussian_balls
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
