import C30RTod5TheFixedSharpFillingProducesTheSameTrueLimitAndMovingPhysicalJetsR3
import C30RTod5TheSameSharpComparisonRoomsActuallyGiveEveryOriginalMovingMaximalGermR3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology BoundedContinuousFunction ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B]

/-- Coherently return the local pressure/jet limit to the same
original sequence after a cofinal reindexing; both height and
first derivatives retain the actual original solution. -/
def C30RTod5FilledSharpPhysicalLimitJetGerm.return_along
    {A : ActualSpatialMetricAtlas B} {D : ActualFillingNativeADMAtlas A} {u : ℕ→B→ᵇℝ}
    {p : B} {x : SpaceModel} (r : ℕ→ℕ) (rm : StrictMono r)
    (R : C30RTod5FilledSharpPhysicalLimitJetGerm A D (u∘r) p x) :
    C30RTod5FilledSharpPhysicalLimitJetGerm A D u p x where
  germ :=
    { W := R.germ.W
      openW := R.germ.openW
      center := R.germ.center
      height := R.germ.height
      smooth := R.germ.smooth
      readHeight := fun z Z=>by
        obtain ⟨i,q,il,ql,l⟩ := R.germ.readHeight z Z
        exact ⟨r∘i,q,rm.tendsto_atTop.comp il,ql,l⟩
      strict := R.germ.strict
      divZero := R.germ.divZero }
  subseq := r∘R.subseq
  cofinal := rm.comp R.cofinal
  movingJet := R.movingJet

private theorem c30rTod5_same_written_timelike_axis_has_a_positive_frame
    (G : Cov2) (z T : SpaceTimeModel) (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jg : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (time : chartB G z T T<0) :
    ∃ P : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      (∀ a b,chartB G z a b=graphMinkowskiPair (P a) (P b)) ∧ 0<P T 0 := by
  by_cases h : 0<J T 0
  · exact ⟨J,Jg,h⟩
  have ne : J T 0≠0 := by
    intro zero
    rw [Jg,graphMinkowskiPair,zero,mul_zero,neg_zero,zero_add] at time
    exact (not_lt_of_ge (Finset.sum_nonneg (fun i _=>mul_self_nonneg ((J T) i.succ)))) time
  let F : SpaceTimeModel≃L[ℝ]SpaceTimeModel := J.trans (ContinuousLinearEquiv.neg ℝ)
  have Fv (v : SpaceTimeModel) : F v= -(J v) := by
    simp only [F,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.neg_apply]
  refine ⟨F,?_,?_⟩
  · intro a b
    rw [Jg,Fv,Fv]
    simp only [graphMinkowskiPair,PiLp.neg_apply,neg_mul_neg]
  · rw [Fv,PiLp.neg_apply]
    exact neg_pos.mpr ((lt_or_eq_of_le (le_of_not_gt h)).resolve_right ne)

/-- The same genuine fixed comparison observer first rules out
bad Killing lapse heights, then gives an unrotated native R11
room for every cofinal subsequence with a height limit. It works
also in the real cap bands, where the comparison observer is
built from the true temporal filled clock, rather than treating
a cap as a copy of the original Einstein--Maxwell exterior. -/
theorem c30rTod5_the_actual_fixed_filling_observer_produces_its_own_native_slope_and_moving_maximal_germs
    (A : ActualSpatialMetricAtlas B) (D : ℝ→ActualFillingNativeADMAtlas A)
    (t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ)
    (C : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,(D (t n)).pressureAdmissible 0 (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A (D (t n)) 0 (u n)=0)
    (p : B) (x : SpaceModel) (V : Set SpaceModel) (Vo : IsOpen V)
    (Vt : V⊆(A.chart p).target) (N : ℕ) (lo hi : ℝ)
    (H : ∀ n≥N,∀ y∈V,u n ((A.chart p).symm y)∈Icc lo hi) :
    let G := fun t=>(D t).metricAt 0 p
    let w := fun n=>u n∘(A.chart p).symm
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N) →
    (∃ (r : ℝ) (l : NNReal),0<r ∧ ball x r⊆(A.chart p).target ∧
      ∀ᶠ n in atTop,LipschitzOnWith l (w n) (ball x r)) ∧
    ∀ (d : ℕ→ℕ),StrictMono d→∀ a,
      Tendsto (fun n=>w (d n) x) atTop (𝓝 a)→
      Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (D s) (u∘d) p x) := by
  intro G w packets
  obtain ⟨R⟩ := packets
  obtain ⟨ρ,ell,m,M,ρp,mp,_,ρR,price⟩ :=
    c30rTod5_the_actual_cofinal_sharp_heights_pay_their_own_unrotated_lipschitz_pressure_and_future_conormal_price
      (fun _=>B) (fun _=>A) (fun n=>D (t n)) (fun _=>p) u (fun _=>0) t s ts G w
      C P Z V Vo x N lo hi H (fun _ _=>Vt) (fun _ _ _ _=>rfl) (fun _ _ _ _ _=>rfl) R
  have bt : ball x ρ⊆(A.chart p).target := ρR.trans (R.sub.trans Vt)
  refine ⟨⟨ρ,ell,ρp,bt,price.mono (fun _ h=>h.1)⟩,?_⟩
  intro d dm a al
  let U := R.J×ˢ((fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' R.V)
  have Uo : IsOpen U := R.openJ.prod (R.openV.preimage (continuous_snd.comp actualAxisRepack.continuous))
  let q := actualAxisRepack.symm (a,x)
  let T := actualAxisRepack.symm ((1:ℝ),R.v)
  have Q : (s,q)∈U := by
    refine ⟨R.sJ,?_⟩
    change (actualAxisRepack (actualAxisRepack.symm (a,x))).2∈R.V
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using R.xV
  have actual (z : ℝ×SpaceTimeModel) (X : z∈U) :
      (G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
        ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b) := by
    simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using
      R.real z.1 X.1 (actualAxisRepack z.2).2 X.2 (actualAxisRepack z.2).1
  have tw : chartB (G s) q T T<0 :=
    (R.time s R.sJ x R.xV a).1.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos R.δ0))
  obtain ⟨J,BJ⟩ := (actual (s,q) Q).2.2
  obtain ⟨J₀,JJ,Jtime⟩ := c30rTod5_same_written_timelike_axis_has_a_positive_frame (G s) q T J BJ tw
  have frame (z : ℝ×SpaceTimeModel) (X : z∈U) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (J a) (J b) := by
    obtain ⟨J,A⟩ := (actual z X).2.2
    exact ⟨J,fun a b=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator
      (G z.1) z.2 a b (actual z X).2.1).trans (A a b)⟩
  have Jpair (a b : SpaceTimeModel) :
      actualFillingPair4 (G s q) a b=graphMinkowskiPair (J₀ a) (J₀ b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G s) q a b (actual (s,q) Q).2.1).trans (JJ a b)
  have dd : Tendsto d atTop atTop := dm.tendsto_atTop
  have pc : ∀ᶠ n in atTop,LipschitzOnWith ell (w (d n)) (ball x ρ) ∧
      ∀ y∈ball x ρ,
        let v := (actualGraphFullJetDisplay (w (d n)) y).2.2
        v∈closedBall (0:SpaceModel) M ∧
        m≤actualGraphJointParameterPressure G (t (d n),y,w (d n) y,v) ∧
        0<((fun i=>c30rLead14OriginalConormal v i) ⬝ᵥ (fun i=>T i)) :=
    dd.eventually price
  obtain ⟨E⟩ := c30rTod5_same_old_heights_and_true_normal_price_enter_one_compact_physical_R11_room
    G U Uo R.jet (fun z X=>(actual z X).1) s a x Q (actual (s,q) Q).2.1
    J₀ Jpair T tw Jtime (t∘d) (w∘d) (ts.comp dd) al ρ m M ρp mp ell pc
  obtain ⟨Room,Ball⟩ := E.restrict_to_the_prescribed_true_original_chart_buffer ρ ρp
  obtain ⟨k,late⟩ := eventually_atTop.mp (Room.eventuallyInside.and pc)
  let r (n : ℕ) := k+n
  have rm : StrictMono r := fun _ _ e=>Nat.add_lt_add_left e k
  let j := d∘r
  have jl : Tendsto j atTop atTop := dd.comp rm.tendsto_atTop
  have data (n : ℕ) := late (r n) (Nat.le_add_right k n)
  have rad : ball x Room.d₁⊆ball x ρ := ball_subset_ball Ball.le
  obtain ⟨W⟩ := c30rTod5_the_fixed_true_sharp_filling_limit_retains_its_physical_R11_moving_jets
    A D p x (u∘j) (t∘j) s (fun n p=>(C (j n) p).of_le (by simp)) (fun n=>P (j n)) (fun n=>Z (j n))
    U Uo Room.O R.jet (fun z X=>(actual z X).1) (fun z X=>(actual z X).2.1) frame
    Room.event Room.pressure T Room.P Room.pcompact (fun n=>(data n).1.1) Room.pins
    (ts.comp jl) Room.K Room.kcompact Room.kconvex Room.chamber ell Room.R Room.d Room.d₁ Room.b
    Room.rpos Room.small Room.room Room.buffer (rad.trans bt)
    (fun n=>(data n).2.1.mono rad) (fun n=>(data n).1.2.1) (fun n=>(data n).1.2.2)
  exact ⟨C30RTod5FilledSharpPhysicalLimitJetGerm.return_along r rm W⟩

#print axioms c30rTod5_the_actual_fixed_filling_observer_produces_its_own_native_slope_and_moving_maximal_germs
end
end EMClassification.Tod4
