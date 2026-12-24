import TOD4_GRAPH_APPENDIX_ACTUAL_C1_PHYSICAL_LINEAR_FAMILY_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_QUOTIENT_ROUGH_WEAK
import TOD4_GRAPH_ACTUAL_FAMILY_QUOTIENT_COMMON_CHORD_PRICE

/-! Production of local elliptic quotient data from one same
quasilinear graph on its actual jet set. Rademacher is used for
both endpoints, with real Haar translation for the second. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_same_source_produces_prescribed_uniform_linear_quotients
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (K : Set ActualGraphFullJet) (M : ℝ) (M0 : 0≤M) (ell0 : ℝ)
    (hf : ∀ i z,z∈K→DifferentiableAt ℝ (F i) z)
    (hfD : ∀ i,ContinuousOn (fderiv ℝ (F i)) K)
    (hg : ∀ z,z∈K→DifferentiableAt ℝ G z)
    (hgD : ContinuousOn (fderiv ℝ G) K)
    (Fprice : ∀ i a,a∈K→‖fderiv ℝ (F i) a‖≤M)
    (Gprice : ∀ a∈K,‖fderiv ℝ G a‖≤M)
    (ell : ∀ z∈K,∀ a : SpaceModel,ell0*‖a‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F i) z (0,0,endUnitAxis j)*a j)*a i)
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (U W : Set SpaceModel) (hUW : W⊆U) (H : ℝ)
    (hShift : ∀ k : Ix3,∀ h : ℝ,0 < |h|→|h|<H→∀ x∈W,x+h • endUnitAxis k∈U)
    (seg : ∀ k : Ix3,∀ h : ℝ,0 < |h|→|h|<H→
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈W →
        ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u (endUnitAxis k) h x t∈K)
    (weq : ∀ φ : SpaceModel→ℝ,∀ L' : NNReal,LipschitzWith L' φ → tsupport φ⊆U →
      let Wφ := stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) φ
      Integrable Wφ volume ∧ (∫ x,Wφ x)=0) :
    ∀ k : Ix3,∀ h : ℝ,0 < |h|→|h|<H→
      Nonempty (ActualGraphLocalLinearWeakData (actualGraphDifferenceQuotient u (endUnitAxis k) h) W ell0 (M+(L:ℝ)*M)) := by
  have price := actualGraph_true_quotient_prescribed_physical_loads F G K M M0 hfD hgD Fprice Gprice L
  intro k h hh hh'
  let e := endUnitAxis k
  let w := actualGraphDifferenceQuotient u e h
  let a := fun i=>actualGraphChordAverage (F i) u e h
  let g := actualGraphChordAverage G u e h
  let A := fun y i j=>a i (0,0,endUnitAxis j) y
  let P := fun y i=>a i (e,0,0) y+w y*a i (0,1,0) y
  let c := fun y i=>g (0,0,endUnitAxis i) y
  let Q := fun y=>g (e,0,0) y+w y*g (0,1,0) y
  have av (i : Ix3) (d : ActualGraphFullJet) : Measurable (a i d) :=
    actualGraph_chord_average_measurable (F i) u hu.continuous e h d
  have gv (d : ActualGraphFullJet) : Measurable (g d) :=
    actualGraph_chord_average_measurable G u hu.continuous e h d
  have wv : Measurable w := (actualGraph_difference_quotient_lipschitz u L hu e h).continuous.measurable
  have hd : h≠0 := abs_pos.mp hh
  have en (x : SpaceModel) (seg' : ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u e h x t∈K) :
      (∀ i,ContinuousOn (fun t=>fderiv ℝ (F i) (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1)) ∧
      ContinuousOn (fun t=>fderiv ℝ G (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1) :=
    ⟨fun i=>(hfD i).comp (actualGraph_actual_chord_continuous u x e h).continuousOn seg',
      hgD.comp (actualGraph_actual_chord_continuous u x e h).continuousOn seg'⟩
  refine ⟨{
    A := A, P := P, c := c, Q := Q,
    mA := fun i j=>av i (0,0,endUnitAxis j),
    mP := fun i=>(av i (e,0,0)).add (wv.mul (av i (0,1,0))),
    mc := fun i=>gv (0,0,endUnitAxis i),
    mQ := (gv (e,0,0)).add (wv.mul (gv (0,1,0))),
    coefficients := ?_,
    weak := ?_
  }⟩
  · filter_upwards [seg k h hh hh'] with x hx hW
    have q := price u hu x k h hd (hx hW)
    exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2,
      actualGraph_average_principal_coercivity F u x e h ell0 (en x (hx hW)).1
        (fun t ht b=>ell _ (hx hW t ht) b)⟩
  · have Du := hu.ae_differentiableAt (μ:=(volume : Measure SpaceModel))
    have shift := (measurePreserving_add_left (volume : Measure SpaceModel) (h • e)).quasiMeasurePreserving.ae Du
    have hSame : ∀ᵐ x ∂(volume : Measure SpaceModel),DifferentiableAt ℝ u (x+h • e) := by
      simpa only [add_comm (h • e)] using shift
    have HJet : ∀ᵐ x ∂(volume : Measure SpaceModel),x∈W →
        DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ u (x+h • e) ∧
        (∀ i t,t∈Icc (0:ℝ) 1→DifferentiableAt ℝ (F i) (actualGraphOriginalChord u e h x t)) ∧
        (∀ i,ContinuousOn (fun t=>fderiv ℝ (F i) (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1)) ∧
        (∀ t,t∈Icc (0:ℝ) 1→DifferentiableAt ℝ G (actualGraphOriginalChord u e h x t)) ∧
        ContinuousOn (fun t=>fderiv ℝ G (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1) := by
      filter_upwards [Du,hSame,seg k h hh hh'] with x hx hs hz hw
      exact ⟨hx,hs,fun i t ht=>hf i _ (hz hw t ht),(en x (hz hw)).1,
        fun t ht=>hg _ (hz hw t ht),(en x (hz hw)).2⟩
    exact actualGraph_true_quotient_rough_weak F G u e h hd U W hUW (hShift k h hh hh') HJet weq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_source_produces_prescribed_uniform_linear_quotients
