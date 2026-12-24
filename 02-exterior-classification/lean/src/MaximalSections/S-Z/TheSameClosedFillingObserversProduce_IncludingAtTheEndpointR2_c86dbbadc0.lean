import C30RTod5TheSameClosedPhysicalFamilyOpensAtBothActualParameterEndpointsR3
import C30RTod5TheGenuineComparisonRoomsOfOneCompactSharpFillingPayItsWholeMovingLimitR3
import C30RTod5ThePhysicalSharpClockAndOneTrueFixedComparisonActuallyProduceTheLocalCompactOrbitRoomR5

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [CompactSpace B]

/-- The physical data used at a real orbit on the fixed finite filling.
On a true core the clock may be one retained late height; on an actual
model/join room it may be the original temporal clock. The angle is
that of the moving real spacelike normals at their graph events;
joint metric jets, pressure floors, and transformed graph regularity
are deliberately not supplied here. -/
structure C30RTod5ObservedPhysicalComparisonChart
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (t : ℕ→ℝ) (u : ℕ→B→ᵇℝ) (p : B) (x : SpaceModel) where
  V : Set SpaceModel
  Vo : IsOpen V
  xV : x∈V
  VT : V⊆(A.chart p).target
  w : SpaceModel→ℝ
  wc : ContDiffOn ℝ ∞ w V
  c : ℝ
  v : SpaceModel
  Bprice : ℝ
  Bpos : 0≤Bprice
  N : ℕ
  pressure : 0<graphActualClockSquare ((F.nativeSharp s).metricAt 0 p)
    (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (0,x))
  timelike : let G := (F.nativeSharp s).metricAt 0 p
    let W := actualAxisRepack.symm ((1:ℝ),v)
    chartB G (actualAxisRepack.symm (0,x)) W W<0
  timeSign : 0<fderiv ℝ (c30rTod5TrueComparisonClock w c) (actualAxisRepack.symm (0,x))
    (actualAxisRepack.symm ((1:ℝ),v))
  angle : ∀ n≥N,∀ y∈V,
    let G := (F.nativeSharp (t n)).metricAt 0 p
    let h := u n∘(A.chart p).symm
    let z := actualGraphTiltedRepackImmersion h y
    let f := -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z)
      (graphActualTemporalObserver G (c30rTod5TrueComparisonClock w c) z)
    0<f ∧ f≤Bprice

/-- The fixed finite filling closes its compact moving-limit step
with the observers of its actual compact rooms. At the lower
parameter end this uses the true local quadratic readback into the
closed family (and the continuous square root on that same band).
No extension of the spacetime tensor outside its given physical
parameters, or identification of tilted and stationary derivatives,
is used to extract the actual limit. -/
theorem c30rTod5_every_filled_physical_limit_at_a_closed_parameter_is_returned_by_its_true_compact_comparison_charts
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ) (δp : 0<δ) (δ1 : δ<1)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target →
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (J a) (J b))
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ))
    (ts : Tendsto t atTop (𝓝 s)) (u : ℕ→B→ᵇℝ) (x₀ : B)
    (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n))
    (lo hi : ℝ) (H : ∀ n x,u n x∈Icc lo hi)
    (rooms : ∀ p y,y∈(A.chart p).target →
      Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s.val (fun n=>(t n).val) u p y)) :
    ∃ (w : B→ᵇℝ) (d : ℕ→ℕ),StrictMono d ∧ Tendsto (u∘d) atTop (𝓝 w) ∧
      ∀ p y,y∈(A.chart p).target →
        Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (F.nativeSharp s.val) (u∘d) p y) := by
  obtain ⟨ρ,χ,e,ep,hρ,χc,r₀,χ₀,read,maps⟩ :=
    c30rTod5_actual_closed_parameter_chart δ δp δ1 s
  let J := Ioo ((0:ℝ)-e) (0+e)
  let D (r : ℝ) := F.nativeSharp (ρ r)
  let t' := χ∘t
  have J₀ : (0:ℝ)∈J := by change 0-e<0 ∧ 0<0+e; constructor <;> linarith only [ep]
  have N₀ : Tendsto t' atTop (𝓝 (0:ℝ)) := by rw [←χ₀]; exact χc.continuousAt.tendsto.comp ts
  have eq (n : ℕ) : ρ (t' n)=(t n).val := read (t n)
  have sm (n : ℕ) (p : B) : ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))
  have P (n : ℕ) : (D (t' n)).pressureAdmissible 0 (u n) := by
    change (F.nativeSharp (ρ (t' n))).pressureAdmissible 0 (u n)
    rw [eq]
    exact (U n).2.2.1
  have Z (n : ℕ) : actualFillingCompactADMPhysicalResidual A (D (t' n)) 0 (u n)=0 := by
    change actualFillingCompactADMPhysicalResidual A (F.nativeSharp (ρ (t' n))) 0 (u n)=0
    rw [eq]
    exact (U n).2.2.2
  have mkRoom (p : B) (x : SpaceModel) (X : x∈(A.chart p).target) :
      ∃ (V : Set SpaceModel) (N : ℕ),IsOpen V ∧ V⊆(A.chart p).target ∧
        Nonempty (C30RTod5SharpCoreComparisonOrbitRoom (fun r=>(D r).metricAt 0 p)
          t' (fun n=>u n∘(A.chart p).symm) 0 x V N) := by
    obtain ⟨R⟩ := rooms p x X
    let G : ℝ→Cov2 := fun r=>(D r).metricAt 0 p
    let T := J×ˢR.V
    let S' := (fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' T
    let φ := c30rTod5TrueComparisonClock R.w R.c
    have s₀ : G 0=(F.nativeSharp s.val).metricAt 0 p := congrArg
      (fun a : ℝ=>(F.nativeSharp a).metricAt 0 p) r₀
    have tn (n : ℕ) : G (t' n)=(F.nativeSharp (t n).val).metricAt 0 p :=
      congrArg (fun a : ℝ=>(F.nativeSharp a).metricAt 0 p) (eq n)
    have reads (r : ℝ) (z : SpaceTimeModel) : G r z=F.G (ρ r) p (actualAxisRepack z).2 := by
      let y := (actualAxisRepack z).2
      have pZ : (F.nativeSharp (ρ r)).metricAt 0 p z=
          (F.nativeSharp (ρ r)).metricAt 0 p (actualFillingNativeADMRead p y) := by
        unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
        rw [ContinuousLinearEquiv.apply_symm_apply]
      exact pZ.trans (F.nativeSharpReadsAllOriginalMetricSlots (ρ r) 0 p y)
    have field (r : ℝ) (z : SpaceTimeModel) (Tz : (r,z)∈S') :
        (G r z).det<0 ∧ (G r z).transpose=G r z ∧
          ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            ∀ a b,chartB (G r) z a b=graphMinkowskiPair (L a) (L b) := by
      have Y : (actualAxisRepack z).2∈(A.chart p).target := R.VT Tz.2
      obtain ⟨L,E⟩ := Lor (ρ r) (maps Tz.1) p (actualAxisRepack z).2 Y
      have sym : (G r z).transpose=G r z := (congrArg Matrix.transpose (reads r z)).trans
        ((F.symmetric (ρ r) p _ Y).trans (reads r z).symm)
      have neg : (G r z).det<0 := by rw [reads]; exact F.negative (ρ r) p _ Y
      refine ⟨neg,sym,L,?_⟩
      intro a b
      exact (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G r) z a b sym).symm.trans
        ((congrArg (fun V : Matrix Ix4 Ix4 ℝ=>actualFillingPair4 V a b) (reads r z)).trans (E a b))
    have jets (a b : Ix4) : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 a b) S' := by
      let f : ℝ×SpaceTimeModel→ℝ×SpaceModel :=
        fun z=>(ρ z.1,(actualAxisRepack z.2).2)
      have fC : ContDiff ℝ ∞ f :=
        (hρ.comp contDiff_fst).prodMk (contDiff_snd.comp (actualAxisRepack.contDiff.comp contDiff_snd))
      exact ((joint p a b).comp fC.contDiffOn (fun z Q=>⟨maps Q.1,R.VT Q.2⟩)).congr
        (fun z _=>congrArg (fun V : Matrix Ix4 Ix4 ℝ=>V a b) (reads z.1 z.2))
    have stat (z : ℝ×SpaceModel) (v : ℝ) :
        G z.1 (actualAxisRepack.symm (0,z.2))=G z.1 (actualAxisRepack.symm (v,z.2)) := by
      rw [reads,reads]
      simp only [ContinuousLinearEquiv.apply_symm_apply]
    have pt : 0<graphActualClockSquare (G 0) φ (actualAxisRepack.symm (0,x)) := by rw [s₀]; exact R.pressure
    have tv : chartB (G 0) (actualAxisRepack.symm (0,x))
        (actualAxisRepack.symm (1,R.v)) (actualAxisRepack.symm (1,R.v))<0 := by rw [s₀]; exact R.timelike
    refine ⟨(A.chart p).target,R.N,(A.chart p).open_target,subset_rfl,?_⟩
    exact c30rTod5_one_real_fixed_comparison_clock_and_original_sharp_family_produce_the_local_bad_height_orbit_room
      G t' (fun n=>u n∘(A.chart p).symm) 0 x (A.chart p).target R.V R.Vo R.VT R.N
      T (isOpen_Ioo.prod R.Vo) ⟨J₀,R.xV⟩ (fun _ Y=>Y.2)
      R.w R.wc R.c lo hi R.Bprice R.Bpos R.v jets (fun z Q=>field z.1 z.2 Q) (fun z _=>stat z)
      pt tv R.timeSign (fun n _ y _=>H n ((A.chart p).symm y))
      (fun n h y Q=>by rw [tn]; exact R.angle n h y Q.2)
  have E := c30rTod5_the_actual_full_compact_comparison_cover_produces_the_same_uniform_filled_maximal_limit_with_all_its_native_jet_germs
    A D u t' 0 N₀ lo hi H sm P Z mkRoom
  change ∃ (w : B→ᵇℝ) (d : ℕ→ℕ),StrictMono d ∧ Tendsto (u∘d) atTop (𝓝 w) ∧
    ∀ p y,y∈(A.chart p).target→
      Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (F.nativeSharp (ρ 0)) (u∘d) p y) at E
  rwa [r₀] at E

#print axioms c30rTod5_every_filled_physical_limit_at_a_closed_parameter_is_returned_by_its_true_compact_comparison_charts
end
end EMClassification.Tod4
