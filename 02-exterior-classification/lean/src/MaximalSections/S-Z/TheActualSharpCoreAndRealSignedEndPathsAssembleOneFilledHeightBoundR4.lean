import C30RTod5TheActualTwoWaySharpFillingPathsPayTheSameNormalizedGraphHeightWithoutOldTemporalityR3

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B]
variable {A : ActualSpatialMetricAtlas B} {F : C30RTod5ActualSameFillingSharpFamily A}
variable {s : ℝ} {W : C30RTod5PhysicalFutureAffineColumn A F s}

def c30rTod5_shiftTrueSharpTimedEvent (r : ℝ) (x : ℝ×B) : ℝ×B := (x.1+r,x.2)

def C30RTod5SharpFilledTimedPathPiece.shiftTheSameStationaryTime
    {a b : ℝ×B} (P : C30RTod5SharpFilledTimedPathPiece A F s W a b) (δ : ℝ) :
    C30RTod5SharpFilledTimedPathPiece A F s W
      (c30rTod5_shiftTrueSharpTimedEvent δ a) (c30rTod5_shiftTrueSharpTimedEvent δ b) where
  c := c30rTod5_shiftTrueSharpTimedEvent δ ∘ P.c
  continuity := by
    exact (((continuous_fst : Continuous (Prod.fst : ℝ×B→ℝ)).add continuous_const).prodMk
      continuous_snd).comp_continuousOn P.continuity
  first := congrArg (c30rTod5_shiftTrueSharpTimedEvent δ) P.first
  last := congrArg (c30rTod5_shiftTrueSharpTimedEvent δ) P.last
  native r h := by
    obtain ⟨p,pS,θD,gD,n,f⟩ := P.native r h
    refine ⟨p,pS,θD.add_const δ,gD,?_⟩
    change let y := A.chart p (P.c r).2
      let G := (F.nativeSharp s).metricAt 0 p
      let v := actualAxisRepack.symm ((1:ℝ),W.v p y)
      let u := actualAxisRepack.symm
        (deriv (fun z=>(P.c z).1+δ) r,(fderiv ℝ ((A.chart p)∘Prod.snd∘P.c) r) 1)
      chartB G (actualFillingNativeADMRead p y) u u<0 ∧
        chartB G (actualFillingNativeADMRead p y) u v<0
    have shiftedRead : deriv (fun t : ℝ=>(P.c t).1+δ) r=
        deriv ((Prod.fst : ℝ×B→ℝ) ∘ P.c) r := (θD.hasDerivAt.add_const δ).deriv
    rw [shiftedRead]
    exact ⟨n,f⟩

theorem C30RTod5TrueSharpFilledTimelikeChain.shiftTheSameStationaryTime
    {a b : ℝ×B} (P : C30RTod5TrueSharpFilledTimelikeChain A F s W a b) (δ : ℝ) :
    C30RTod5TrueSharpFilledTimelikeChain A F s W
      (c30rTod5_shiftTrueSharpTimedEvent δ a) (c30rTod5_shiftTrueSharpTimedEvent δ b) := by
  induction P with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ p P =>
    obtain ⟨q⟩ := p
    exact P.tail ⟨q.shiftTheSameStationaryTime δ⟩

/-- Waiting is available only on the fixed truly future timelike
far reference orbit. It is neither assumed nor used in the
non-temporal sharp core or on the true inner cap. -/
theorem c30rTod5_a_true_far_reference_orbit_pays_all_its_own_positive_waiting_times
    (q : B) (a b : ℝ) (ab : a≤b)
    (h : let y := A.chart q q
      let G := (F.nativeSharp s).metricAt 0 q
      let z := actualFillingNativeADMRead q y
      let T := actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      let V := actualAxisRepack.symm ((1:ℝ),W.v q y)
      chartB G z T T<0 ∧ chartB G z T V<0) :
    C30RTod5TrueSharpFilledTimelikeChain A F s W (a,q) (b,q) := by
  rcases ab.eq_or_lt with rfl|ab
  · exact Relation.ReflTransGen.refl
  let δ := b-a
  let f (t : ℝ) := a+δ*t
  have δp : 0<δ := sub_pos.mpr ab
  have fd (t : ℝ) : HasDerivAt f δ t := by
    convert ((hasDerivAt_id' t).const_mul δ).const_add a using 1 <;> simp [f]
  let P : C30RTod5SharpFilledTimedPathPiece A F s W (a,q) (b,q) :=
    { c := fun t=>(f t,q)
      continuity := ((continuous_iff_continuousAt.mpr (fun t=>(fd t).continuousAt)).prodMk
        continuous_const).continuousOn
      first := by simp [f]
      last := by simp [f,δ,add_sub_cancel_left]
      native := by
        intro r R
        have spaceD : DifferentiableAt ℝ (fun _ : ℝ=>A.chart q q) r :=
          differentiableAt_const (A.chart q q)
        refine ⟨q,A.memSource q,(fd r).differentiableAt,spaceD,?_⟩
        let y := A.chart q q
        let G := (F.nativeSharp s).metricAt 0 q
        let z := actualFillingNativeADMRead q y
        let T := actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
        let V := actualAxisRepack.symm ((1:ℝ),W.v q y)
        change let U := actualAxisRepack.symm (deriv f r,(fderiv ℝ (fun _ : ℝ=>y) r) 1)
          chartB G z U U<0 ∧ chartB G z U V<0
        have U : actualAxisRepack.symm (deriv f r,(fderiv ℝ (fun _ : ℝ=>y) r) 1)=δ • T := by
          have zeroJ : fderiv ℝ (fun _ : ℝ=>y) r=0 := (hasFDerivAt_const (𝕜:=ℝ) y r).fderiv
          rw [(fd r).deriv,zeroJ,ContinuousLinearMap.zero_apply,←map_smul]
          change actualAxisRepack.symm (δ,0)=actualAxisRepack.symm (δ • (1:ℝ),δ • (0:SpaceModel))
          simp
        rw [U]
        change chartB G z (δ • T) (δ • T)<0 ∧ chartB G z (δ • T) V<0
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]
        exact ⟨mul_neg_of_pos_of_neg δp (mul_neg_of_pos_of_neg δp h.1),
          mul_neg_of_pos_of_neg δp h.2⟩ }
  exact Relation.ReflTransGen.single ⟨P⟩

/-- The actual old cores need only communicate with their own far
references. The single outer join moves between those references.
The signed local end paths may reach different base points and
have different times in the two directions. This yields one
physical two-sided bound for the whole fixed filling without
assuming a globally timelike stationary coordinate. -/
theorem c30rTod5_the_same_two_core_and_actual_signed_end_paths_pay_a_whole_true_sharp_filling_clock_bound
    (q₀ q₁ : B) (K₀ K₁ : Set B) (C D E : ℝ)
    (D0 : 0≤D) (E0 : 0≤E)
    (timeRef : let y := A.chart q₀ q₀
      let G := (F.nativeSharp s).metricAt 0 q₀
      let z := actualFillingNativeADMRead q₀ y
      let T := actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))
      let V := actualAxisRepack.symm ((1:ℝ),W.v q₀ y)
      chartB G z T T<0 ∧ chartB G z T V<0)
    (p₀ : ∀ x∈K₀,C30RTod5TrueSharpFilledTimelikeChain A F s W (-C,q₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s W (0,x) (C,q₀))
    (p₁ : ∀ x∈K₁,C30RTod5TrueSharpFilledTimelikeChain A F s W (-C,q₁) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s W (0,x) (C,q₁))
    (forward : C30RTod5TrueSharpFilledTimelikeChain A F s W (0,q₀) (D,q₁))
    (back : C30RTod5TrueSharpFilledTimelikeChain A F s W (0,q₁) (D,q₀))
    (collar : ∀ x,x∈K₀∪K₁ ∨ ∃ (u v : B) (a b : ℝ),u∈K₀∪K₁∧v∈K₀∪K₁∧a≤E∧b≤E ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s W (-a,u) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s W (0,x) (b,v)) :
    ∀ x,C30RTod5TrueSharpFilledTimelikeChain A F s W (-(C+D+E),q₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s W (0,x) (C+D+E,q₀) := by
  have wait (a b : ℝ) (h : a≤b) : C30RTod5TrueSharpFilledTimelikeChain A F s W (a,q₀) (b,q₀) :=
    c30rTod5_a_true_far_reference_orbit_pays_all_its_own_positive_waiting_times q₀ a b h timeRef
  have core (x : B) (X : x∈K₀∪K₁) :
      C30RTod5TrueSharpFilledTimelikeChain A F s W (-(C+D),q₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s W (0,x) (C+D,q₀) := by
    rcases X with X|X
    · exact ⟨(wait _ _ (by linarith only [D0])).trans (p₀ x X).1,
        (p₀ x X).2.trans (wait _ _ (by linarith only [D0]))⟩
    · have a := forward.shiftTheSameStationaryTime (-(C+D))
      have b := back.shiftTheSameStationaryTime C
      have q : D+ -(C+D)= -C := by ring
      simp only [c30rTod5_shiftTrueSharpTimedEvent,zero_add,q,add_comm D C] at a b
      exact ⟨a.trans (p₁ x X).1,(p₁ x X).2.trans b⟩
  intro x
  rcases collar x with X|⟨u,v,a,b,U,V,ae,be,arrive,leave⟩
  · exact ⟨(wait _ _ (by linarith only [E0])).trans (core x X).1,
      (core x X).2.trans (wait _ _ (by linarith only [E0]))⟩
  · have enter := (core u U).1.shiftTheSameStationaryTime (-a)
    have exit := (core v V).2.shiftTheSameStationaryTime b
    simp only [c30rTod5_shiftTrueSharpTimedEvent,zero_add] at enter exit
    exact ⟨((wait _ _ (by linarith only [ae])).trans enter).trans arrive,
      (leave.trans exit).trans (wait _ _ (by linarith only [be]))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_two_core_and_actual_signed_end_paths_pay_a_whole_true_sharp_filling_clock_bound
