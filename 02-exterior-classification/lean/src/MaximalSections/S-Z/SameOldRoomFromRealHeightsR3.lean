import C30RTod5OldNativePressureChamberR3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

/-- Common geometric/analytic room for the unrotated genuine graph
jets. This is written before any limit graph is produced. The
input clearance below is the actual old pressure price and the
common observer's true sign, not a chosen compact jet chamber. -/
structure C30RTod5OldJetRoom
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (s : ℝ)
    (t : ℕ→ℝ) (w : ℕ→SpaceModel→ℝ) (x : SpaceModel) where
  O : Opens ActualGraphParameterJet
  P : Set ℝ
  K : Set ActualGraphFullJet
  pcompact : IsCompact P
  pins : s∈P
  kcompact : IsCompact K
  kconvex : Convex ℝ K
  event : MapsTo actualGraphNativeFullJetParameterEvent O U
  pressure : ∀ q∈O,0<actualGraphNativeFullJetPressure (G q.1) q.2
  chamber : P×ˢK⊆O
  R : ℝ
  d : ℝ
  d₁ : ℝ
  b : ℝ
  rpos : 0<R
  small : R≤1
  room : 3*R<d
  buffer : d<d₁
  eventuallyInside : ∀ᶠ n in atTop,t n∈P ∧
    (∀ y∈closedBall x d,|w n y|≤b) ∧
    MapsTo (actualGraphFullJetDisplay (w n)) (closedBall x d) K

set_option maxHeartbeats 0 in
theorem c30rTod5_same_old_heights_and_true_normal_price_enter_one_compact_physical_R11_room
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (det : ∀ z∈U,(G z.1 z.2).det<0)
    (s h : ℝ) (x : SpaceModel) (X : (s,actualAxisRepack.symm (h,x))∈U)
    (sym : (G s (actualAxisRepack.symm (h,x))).transpose=G s (actualAxisRepack.symm (h,x)))
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,actualFillingPair4 (G s (actualAxisRepack.symm (h,x))) a b=graphMinkowskiPair (J a) (J b))
    (W : SpaceTimeModel) (TW : chartB (G s) (actualAxisRepack.symm (h,x)) W W<0)
    (FW : 0<J W 0)
    (t : ℕ→ℝ) (w : ℕ→SpaceModel→ℝ)
    (tL : Tendsto t atTop (𝓝 s)) (hL : Tendsto (fun n=>w n x) atTop (𝓝 h))
    (ρ m M : ℝ) (ρ0 : 0<ρ) (m0 : 0<m) (ell : NNReal)
    (wald : ∀ᶠ n in atTop,LipschitzOnWith ell (w n) (ball x ρ) ∧
      ∀ y∈ball x ρ,
        let p := (actualGraphFullJetDisplay (w n) y).2.2
        p∈closedBall (0:SpaceModel) M ∧
        m≤actualGraphJointParameterPressure G (t n,y,w n y,p) ∧
        0<((fun i=>c30rLead14OriginalConormal p i) ⬝ᵥ (fun i=>W i))) :
    Nonempty (C30RTod5OldJetRoom G U s t w x) := by
  obtain ⟨E,r,K,O,rpos,_hE,kc,kv,EV,Pc,Psub,route⟩ :=
    c30rTod5_original_common_physical_observer_chooses_the_true_native_compact_pressure_chamber
      G U Uo smooth det s h x X sym J F W TW FW m M m0
  let d := min (ρ/4) (min (r/(4*(1+(ell:ℝ)))) 1)
  let R := d/4
  let d₁ := 2*d
  have a0 : 0<4*(1+(ell:ℝ)) := by positivity
  have d0 : 0<d := lt_min (by positivity) (lt_min (div_pos rpos a0) zero_lt_one)
  have dl : d≤ρ/4 := min_le_left _ _
  have dr : d≤r/(4*(1+(ell:ℝ))) := (min_le_right _ _).trans (min_le_left _ _)
  have d1 : d≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have rah : d*(4*(1+(ell:ℝ)))≤r := (le_div_iff₀ a0).mp dr
  have eno : 0≤(ell:ℝ) := NNReal.coe_nonneg _
  have ed : 0≤(ell:ℝ)*d := mul_nonneg eno d0.le
  have de : (ell:ℝ)*d≤r/2 := by nlinarith only [rah,d0,ed,rpos]
  have dR : d≤r := by nlinarith only [rah,d0,ed,rpos]
  have dρ : d<ρ := dl.trans_lt (by linarith)
  let P := closedBall s r
  have htail : ∀ᶠ n in atTop,w n x∈ball h (r/2) :=
    hL.eventually (ball_mem_nhds h (half_pos rpos))
  have ttail : ∀ᶠ n in atTop,t n∈ball s r := tL.eventually (ball_mem_nhds s rpos)
  refine ⟨{
    O:=O, P:=P, K:=K, pcompact:=isCompact_closedBall _ _, pins:=mem_closedBall_self rpos.le,
    kcompact:=kc, kconvex:=kv, event:=EV, pressure:=Pc, chamber:=Psub,
    R:=R,d:=d,d₁:=d₁,b:=|h|+r,
    rpos:=by dsimp only [R]; positivity,
    small:=by dsimp only [R]; linarith only [d1],
    room:=by dsimp only [R]; linarith only [d0],
    buffer:=by dsimp only [d₁]; linarith only [d0],
    eventuallyInside:=?_ }⟩
  filter_upwards [ttail,htail,wald] with n tp hp hn
  have tn : t n∈P := ball_subset_closedBall tp
  have ctl (y : SpaceModel) (Y : y∈closedBall x d) : w n y∈closedBall h r := by
    have yρ : y∈ball x ρ := mem_ball.mpr ((mem_closedBall.mp Y).trans_lt dρ)
    have xρ : x∈ball x ρ := mem_ball_self ρ0
    have E := (hn.1.dist_le_mul y yρ x xρ).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp Y) eno)
    have R := dist_triangle (w n y) (w n x) h
    exact mem_closedBall.mpr (by linarith only [E,R,de,mem_ball.mp hp])
  refine ⟨tn,?_,?_⟩
  · intro y Y
    have A : |w n y-h|≤r := by simpa only [Real.dist_eq] using mem_closedBall.mp (ctl y Y)
    exact (show |w n y|≤|w n y-h|+|h| by
      simpa only [sub_add_cancel] using abs_add_le (w n y-h) h).trans (by linarith only [A])
  · intro y Y
    have yρ : y∈ball x ρ := mem_ball.mpr ((mem_closedBall.mp Y).trans_lt dρ)
    have yr := (closedBall_subset_closedBall dR) Y
    let p := (actualGraphFullJetDisplay (w n) y).2.2
    obtain ⟨Pp,Pm,sign⟩ := hn.2 y yρ
    exact route (t n) tn y yr (w n y) (ctl y Y) p Pp Pm sign

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_same_old_heights_and_true_normal_price_enter_one_compact_physical_R11_room
