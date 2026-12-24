import TOD4_S1_ACTUAL_SAME_BOUNDED_ARC_LIMIT_MOVING_ENDS_NONCOLLAPSE

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1100000 in
/-- Once the actual graph excludes a whole strictly spacelike
unlabelled segment, a future arc from the past-only band to the
future-only band has one genuine turn time. No finiteness of
contacts or auxiliary derivative of the labels is assumed. -/
theorem actualS1_original_graph_causal_tags_force_one_common_turn_time
    (P F : Set ℝ) (Po : IsOpen P) (Fo : IsOpen F) (l : ℝ) (l0 : 0<l)
    (start : 0∈P) (finish : l∈F)
    (PR : ∀ s∈Icc (0:ℝ) l,∀ t∈Icc (0:ℝ) l,s≤t→t∈P→s∈P)
    (FR : ∀ s∈Icc (0:ℝ) l,∀ t∈Icc (0:ℝ) l,s≤t→s∈F→t∈F)
    (sep : ∀ t∈Icc (0:ℝ) l,t∈P→t∉F)
    (gap : ∀ a b : ℝ,0≤a→a<b→b≤l→∃ s∈Ioo a b,s∈P∨s∈F) :
    ∃ t∈Ioo (0:ℝ) l,t∉P ∧ t∉F ∧ Ico 0 t⊆P ∧ Ioc t l⊆F := by
  let A := Icc (0:ℝ) l∩P
  have AN : A.Nonempty := ⟨0,⟨⟨le_rfl,l0.le⟩,start⟩⟩
  have AB : BddAbove A := ⟨l,fun _ T=>T.1.2⟩
  let t := sSup A
  obtain ⟨r,r0,RP⟩ := Metric.isOpen_iff.mp Po 0 start
  let s := min (r/2) (l/2)
  have s0 : 0<s := lt_min (half_pos r0) (half_pos l0)
  have sl : s≤l := (min_le_right _ _).trans (half_le_self l0.le)
  have sr : s<r := (min_le_left _ _).trans_lt (half_lt_self r0)
  have sP : s∈P := RP (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos s0]; exact sr)
  have t0 : 0<t := s0.trans_le (le_csSup AB ⟨⟨s0.le,sl⟩,sP⟩)
  obtain ⟨δ,δ0,Fδ⟩ := Metric.isOpen_iff.mp Fo l finish
  let z := l-min (δ/2) (l/2)
  have m0 : 0<min (δ/2) (l/2) := lt_min (half_pos δ0) (half_pos l0)
  have z0 : 0≤z := sub_nonneg.mpr ((min_le_right _ _).trans (half_le_self l0.le))
  have zl : z<l := sub_lt_self _ m0
  have zF : z∈F := Fδ (by
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr zl.le)]
    change -(l-min (δ/2) (l/2)-l)<δ
    linarith only [(min_le_left (δ/2) (l/2)).trans_lt (half_lt_self δ0)])
  have tZ : t≤z := csSup_le AN (fun u U=>by
    by_contra! Z
    exact sep u U.1 U.2 (FR z ⟨z0,zl.le⟩ u U.1 Z.le zF))
  have tl : t<l := tZ.trans_lt zl
  have left : Ico (0:ℝ) t⊆P := by
    intro u U
    obtain ⟨v,V,Vt⟩ := (lt_csSup_iff AB AN).mp U.2
    exact PR u ⟨U.1,(U.2.trans tl).le⟩ v V.1 Vt.le V.2
  have right : Ioc t l⊆F := by
    intro u U
    by_contra N
    obtain ⟨v,VT,R⟩ := gap t u t0.le U.1 U.2
    have V : v∈Icc (0:ℝ) l := ⟨(t0.trans VT.1).le,VT.2.le.trans U.2⟩
    rcases R with P₀|F₀
    · exact VT.1.not_ge (le_csSup AB ⟨V,P₀⟩)
    · exact N (FR v V u ⟨(t0.trans U.1).le,U.2⟩ VT.2.le F₀)
  have tP : t∉P := by
    intro T
    obtain ⟨d,d0,W⟩ := Metric.isOpen_iff.mp Po t T
    let z := t+min (d/2) ((l-t)/2)
    have m0 : 0<min (d/2) ((l-t)/2) := lt_min (half_pos d0) (half_pos (sub_pos.mpr tl))
    have tz : t<z := lt_add_of_pos_right _ m0
    have zl : z≤l := by
      have U := min_le_right (d/2) ((l-t)/2)
      change t+min (d/2) ((l-t)/2)≤l
      linarith only [tl,U]
    have zP : z∈P := W (by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr tz.le),show z-t=min (d/2) ((l-t)/2) from by unfold z; ring]
      exact (min_le_left _ _).trans_lt (half_lt_self d0))
    exact sep z ⟨(t0.trans tz).le,zl⟩ zP (right ⟨tz,zl⟩)
  have tF : t∉F := by
    intro T
    obtain ⟨d,d0,W⟩ := Metric.isOpen_iff.mp Fo t T
    let z := t-min (d/2) (t/2)
    have m0 : 0<min (d/2) (t/2) := lt_min (half_pos d0) (half_pos t0)
    have zt : z<t := sub_lt_self _ m0
    have z0 : 0≤z := sub_nonneg.mpr ((min_le_right _ _).trans (half_le_self t0.le))
    have zF : z∈F := W (by
      rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr zt.le),
        show -(z-t)=min (d/2) (t/2) from by unfold z; ring]
      exact (min_le_left _ _).trans_lt (half_lt_self d0))
    exact sep z ⟨z0,(zt.trans tl).le⟩ (left ⟨z0,zt⟩) zF
  exact ⟨t,⟨t0,tl⟩,tP,tF,left,right⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_graph_causal_tags_force_one_common_turn_time
