import RAY_ACTUAL_REVERSE_TIME_FLIGHT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

abbrev BeamCoordinates := ℝ × GeodesicState

/-- A written germ of the genuine geodesic backward map. First slot is
elapsed positive time; terminal velocity in the second slot is future-oriented.
The result also carries future-oriented velocity in the starting chart. -/
structure BackwardGerm (p q : M) (a : BeamCoordinates)
    (f : BeamCoordinates → GeodesicState) : Prop where
  smooth : ContDiffAt ℝ (1+1) f a
  flight : ∀ᶠ b in 𝓝 a, (f b).1 ∈ (extChartAt STModel p).target ∧
    H.Flight b.1 (phaseOut p (f b)) (phaseOut q b.2)

variable {H} {p q z : M} {a : BeamCoordinates}
    {f g : BeamCoordinates → GeodesicState}

theorem reverseAt_germ {O : Set SpaceTimeModel} {x : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O x) (ha : a ∈ reverseDomain A)
    (hO : O ⊆ (extChartAt STModel p).target) : H.BackwardGerm p p a A.reverseAt := by
  refine ⟨A.reverseAt_smooth ha.1 ha.2,?_⟩
  filter_upwards [(reverseDomain_open A).eventually_mem ha] with b hb
  obtain ⟨c,hc,h₀,_⟩ := A.reverseAt_arc hb.1 hb.2
  refine ⟨?_,reverseAt_flight (H:=H) A hb hO⟩
  rw [← h₀]
  exact hO (hc 0 (left_mem_Icc.mpr hb.1.le)).1

/-- Hold the already-traversed tail duration fixed, but vary the elapsed
total. The head duration absorbs that variation. -/
theorem BackwardGerm.comp_shift (hTail : H.BackwardGerm q z a g)
    {r : ℝ} (hHead : H.BackwardGerm p q (r,g a) f) :
    H.BackwardGerm p z (r+a.1,a.2)
      (fun b => f (b.1-a.1, g (a.1,b.2))) := by
  let T := fun b : BeamCoordinates => (a.1,b.2)
  let R := fun b : BeamCoordinates => (b.1-a.1, g (T b))
  let c : BeamCoordinates := (r+a.1,a.2)
  have hTval : T c = a := by cases a; rfl
  have hT : ContDiffAt ℝ (1+1) T c :=
    contDiffAt_const.prodMk contDiffAt_snd
  have hRval : R c = (r,g a) := by
    change (r+a.1-a.1, g (T c)) = _
    rw [add_sub_cancel_right,hTval]
  have hR : ContDiffAt ℝ (1+1) R c := by
    have hg := hTail.smooth
    rw [← hTval] at hg
    exact (contDiffAt_fst.sub contDiffAt_const).prodMk (hg.comp c hT)
  refine ⟨?_,?_⟩
  · have hf := hHead.smooth
    rw [← hRval] at hf
    exact hf.comp c hR
  · have htail := hTail.flight
    have hhead := hHead.flight
    rw [← hTval] at htail
    rw [← hRval] at hhead
    filter_upwards [hT.continuousAt.tendsto.eventually htail,
        hR.continuousAt.tendsto.eventually hhead] with b ht hh
    refine ⟨hh.1,?_⟩
    have hc := hh.2.comp ht.2
    change H.Flight (b.1-a.1+a.1) _ (phaseOut z b.2) at hc
    rwa [sub_add_cancel] at hc

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.reverseAt_germ
#print axioms EMClassification.ClassificationInput.BackwardGerm.comp_shift
