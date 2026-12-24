import STATIONARY_TRUE_PAIRING_READBACK
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open scoped Manifold

namespace EMClassification

section LocalPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Local actual pairing continuity in genuine charts. `hC` is read from
the original joint flow smoothness on the common product chart, not from
a choice of unrelated spatial derivatives at each time. -/
theorem stationary_local_physical_pairing_continuousOn
    (g : MetricField M) (hg : SmoothTwoTensor g) (V : (x : M) → TVec x)
    (hV : ContinuousDirection V) (φ : StationaryFlow M)
    (p q x : M) (hx : x ∈ (extChartAt STModel p).source) (w : TVec x)
    {J : Set ℝ} {U : Set (ℝ × SpaceTimeModel)} (hU : IsOpen U)
    (hUline : Set.MapsTo (fun t : ℝ => (t,extChartAt STModel p x)) J U)
    (hTarget : ∀ t ∈ J, φ.eval t x ∈ (extChartAt STModel q).source)
    (hφd : ∀ t ∈ J, MDifferentiableAt STModel STModel (φ.eval t) x)
    (hparam : ContinuousOn (fun t => extChartAt STModel q (φ.eval t x)) J)
    (hC : ContDiffOn ℝ 1 (fun a : ℝ × SpaceTimeModel =>
      extChartAt STModel q (φ.eval a.1 ((extChartAt STModel p).symm a.2))) U) :
    ContinuousOn (fun t => g (φ.eval t x)
      (mfderiv STModel STModel (φ.eval t) x w) (V (φ.eval t x))) J := by
  let e := extChartAt STModel p
  let d := extChartAt STModel q
  let z := fun t : ℝ => d (φ.eval t x)
  let P := fun t : ℝ => mfderiv STModel STModel (φ.eval t) x w
  let u : SpaceTimeModel := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e x w
  let G : ℝ × SpaceTimeModel → SpaceTimeModel := fun a => d (φ.eval a.1 (e.symm a.2))
  let wc : ℝ → SpaceTimeModel := fun t => mfderiv STModel 𝓘(ℝ,SpaceTimeModel) d (φ.eval t x) (P t)
  have hZ : Set.MapsTo z J d.target := fun t ht => d.map_source (hTarget t ht)
  have hWC : ContinuousOn wc J := by
    refine (jointChartSpatialDifferential_continuousOn G hU hC (e x) u hUline).congr ?_
    intro t ht
    have hgdiff := (hC.differentiableOn (by simp) (t,e x) (hUline ht)).differentiableAt (hU.mem_nhds (hUline ht))
    have hSlice := jointChartSpatialDifferential_eq_slice G t (e x) u hgdiff
    have hφx : MDifferentiableAt STModel STModel (φ.eval t) (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact hφd t ht
    have hT : φ.eval t (e.symm (e x)) ∈ (chartAt SpaceTimeModel q).source := by
      rw [e.left_inv hx]
      simpa only [extChartAt_source] using hTarget t ht
    have hr := writtenChart_actual_chain (φ.eval t) p q (e x) u (e.map_source hx) hφx hT
    let K : SpaceTimeModel → SpaceTimeModel := fun y => G (t,y)
    change mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) K (e x) u =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) d (φ.eval t (e.symm (e x)))
        (mfderiv STModel STModel (φ.eval t) (e.symm (e x))
          (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e x) u)) at hr
    rw [e.left_inv hx] at hr
    have hInv : mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e x) u = w :=
      physicalTangent_chart_right_inverse_at_source p x hx w
    let push : TVec x → SpaceTimeModel := fun a =>
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) d (φ.eval t x)
        (mfderiv STModel STModel (φ.eval t) x a)
    have hh : push (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e x) u) = wc t :=
      congrArg push hInv
    have hmodel : mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) K (e x) =
      fderiv ℝ K (e x) := mfderiv_eq_fderiv
    have hev := congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => L u) hmodel
    have hWrite : fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) (e x) u = wc t :=
      hev.symm.trans (hr.trans hh)
    change wc t = fderiv ℝ G (t,e x) (0,u)
    exact hWrite.symm.trans hSlice
  let Wt (t : ℝ) : TVec (d.symm (z t)) :=
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel d.symm (z t) (wc t)
  have hWt : ContinuousOn (fun t =>
      mfderiv STModel 𝓘(ℝ, SpaceTimeModel) d (d.symm (z t)) (Wt t)) J := by
    refine hWC.congr ?_
    intro t ht
    have hh := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := STModel) (x := q) (hZ ht)
    rw [show Set.range STModel = Set.univ from by simp [STModel], mfderivWithin_univ] at hh
    have heval := congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => L (wc t)) hh
    change mfderiv STModel 𝓘(ℝ, SpaceTimeModel) d (d.symm (z t)) (Wt t) = wc t at heval
    exact heval
  refine (physicalPairing_continuousOn_of_chart_direction g hg V hV q z J hparam hZ Wt hWt).congr ?_
  intro t ht
  change g (φ.eval t x) (P t) (V (φ.eval t x)) = g (d.symm (z t))
    (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel d.symm (z t) (wc t)) (V (d.symm (z t)))
  rw [d.left_inv (hTarget t ht)]
  have hInv := physicalTangent_chart_right_inverse_at_source q (φ.eval t x) (hTarget t ht) (P t)
  exact (congrArg (fun a : TVec (φ.eval t x) => g (φ.eval t x) a (V (φ.eval t x))) hInv).symm

end LocalPairing

section GlobalPairing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- Continuity of the genuine metric pairing along the whole real stationary
orbit of the actual pushed physical vector. Pay local chart support at each
t₀; the original smooth joint flow is the only smooth family datum. -/
theorem stationary_true_metric_pairing_continuous (g : MetricField M) (hg : SmoothTwoTensor g)
    (V : (x : M) → TVec x) (hV : ContinuousDirection V) (φ : StationaryFlow M)
    (hφ : ContMDiff (RModel.prod STModel) STModel ((⊤ : ENat) : WithTop ENat)
      (fun a : ℝ × M => φ.eval a.1 a.2)) (hs : StationaryTensor φ g)
    (x : M) (w : TVec x) :
    Continuous (fun t => g (φ.eval t x)
      (mfderiv STModel STModel (φ.eval t) x w) (V (φ.eval t x))) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  let q := φ.eval t₀ x
  let e := extChartAt STModel x
  let d := extChartAt STModel q
  let orbit : ℝ → M := fun t => φ.eval t x
  let G : ℝ × SpaceTimeModel → M := fun a => φ.eval a.1 (e.symm a.2)
  let J : Set ℝ := orbit ⁻¹' d.source
  let W : Set (ℝ × SpaceTimeModel) := Set.univ ×ˢ e.target
  let U : Set (ℝ × SpaceTimeModel) := W ∩ G ⁻¹' d.source
  have hW : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
  have hG : ContinuousOn G W := by
    have hE : ContinuousOn (fun a : ℝ × SpaceTimeModel => e.symm a.2) W :=
      (continuousOn_extChartAt_symm x).comp continuous_snd.continuousOn (fun _ ha => ha.2)
    exact hφ.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hE)
  have hD : IsOpen d.source := isOpen_extChartAt_source q
  have hU : IsOpen U := hG.isOpen_inter_preimage hW hD
  have ho : Continuous orbit := hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hJ : IsOpen J := hD.preimage ho
  have ht₀ : t₀ ∈ J := mem_extChartAt_source q
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hUline : Set.MapsTo (fun t : ℝ => (t,e x)) J U := by
    intro t ht
    refine ⟨⟨Set.mem_univ t,mem_extChartAt_target x⟩, ?_⟩
    change φ.eval t (e.symm (e x)) ∈ d.source
    rw [e.left_inv hx]
    exact ht
  have hDmap : ∀ t ∈ J, φ.eval t x ∈ d.source := fun _ ht => ht
  have hφx : ∀ t ∈ J, MDifferentiableAt STModel STModel (φ.eval t) x :=
    fun t _ => (hs t).1.contMDiffAt.mdifferentiableAt (by simp)
  have hparam : ContinuousOn (fun t => d (φ.eval t x)) J :=
    (continuousOn_extChartAt q).comp ho.continuousOn hDmap
  have hC := stationary_written_joint_contDiffOn φ (hφ.of_le (by simp)) x q U
    (fun a ha => ha.1.2) (fun a ha => by
      have hh := ha.2
      change φ.eval a.1 ((extChartAt STModel x).symm a.2) ∈ (extChartAt STModel q).source at hh
      simpa only [extChartAt_source] using hh)
  have hlocal := stationary_local_physical_pairing_continuousOn g hg V hV φ x q x hx w
    hU hUline hDmap hφx hparam hC
  exact (hlocal t₀ ht₀).continuousAt (hJ.mem_nhds ht₀)

end GlobalPairing

end EMClassification

#print axioms EMClassification.stationary_local_physical_pairing_continuousOn
#print axioms EMClassification.stationary_true_metric_pairing_continuous
