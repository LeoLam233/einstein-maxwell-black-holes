import TOD2_CORNER_GNC_ACTUAL_TIME_ORDER_RING_R2

/-! The true Γ^r_ab remainder is one order higher after varying
the actual stationary time: the O(r) group costs order m, whereas
the quadratic group may have order m−1. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_time_flat_radial_factor
    (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ) (f:SpaceTimeModel→ℝ)
    (F:gncActualTimeFlatOrder O m f) :
    gncActualTimeFlatOrder O (m+1) (fun z=>axisRead 1 z*f z) :=
  ⟨((axisRead 1).contDiff.contDiffOn).mul F.1,gnc_actual_first_time_sheet_rank_gains_one f O o F.1 m F.2⟩

theorem gnc_actual_time_flat_inverse_shift_coefficients
    (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (h2 h3 g22 g23 g33:SpaceTimeModel→ℝ)
    (N:∀x∈O,gncScreenDet (g22 x) (g23 x) (g33 x)≠0)
    (H2:gncActualTimeFlatOrder O m h2) (H3:gncActualTimeFlatOrder O m h3)
    (G22:gncActualTimeFlatOrder O m g22) (G23:gncActualTimeFlatOrder O m g23)
    (G33:gncActualTimeFlatOrder O m g33) :
    gncActualTimeFlatOrder O m (fun z=>gncActualShift2 (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)) ∧
    gncActualTimeFlatOrder O m (fun z=>gncActualShift3 (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)) := by
  let D := fun z=>gncScreenDet (g22 z) (g23 z) (g33 z)
  let sub := fun (f g:SpaceTimeModel→ℝ)=>gnc_actual_time_flat_sub f g O o m
  let mul := fun (f g:SpaceTimeModel→ℝ)=>gnc_actual_time_flat_mul f g O o m
  have S : gncActualTimeFlatOrder O m D := by
    simpa only [D,gncScreenDet,pow_two] using sub _ _ (mul _ _ G22 G33) (mul _ _ G23 G23)
  have I := gnc_actual_time_flat_inv D O o m S N
  refine ⟨?_,?_⟩
  · unfold gncActualShift2
    simp only [div_eq_mul_inv]
    exact mul _ _ (sub _ _ (mul _ _ G23 H3) (mul _ _ G33 H2)) I
  · unfold gncActualShift3
    simp only [div_eq_mul_inv]
    exact mul _ _ (sub _ _ (mul _ _ G23 H2) (mul _ _ G22 H3)) I

theorem gnc_actual_angular_radial_Gamma_time_remainder_one_higher
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ)
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (N:∀x∈O,gncScreenDet (g22 x) (g23 x) (g33 x)≠0)
    (F1:gncActualTimeFlatOrder O n f1)
    (H2:gncActualTimeFlatOrder O (n+1) h2) (H3:gncActualTimeFlatOrder O (n+1) h3)
    (G22:gncActualTimeFlatOrder O (n+1) g22) (G23:gncActualTimeFlatOrder O (n+1) g23)
    (G33:gncActualTimeFlatOrder O (n+1) g33)
    (i j:Ix4) (hi:gncScreenSlot i) (hj:gncScreenSlot j) :
    gncActualTimeFlatOrder O (n+2) (gncTrueAngularRadialConnectionRemainder κ f1 h2 h3 g22 g23 g33 i j) := by
  let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
  let h := fun (a:Ix4)=>if a=2 then h2 else h3
  let X := fun z=>gncActualShift2 (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)
  let Y := fun z=>gncActualShift3 (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)
  let Z := fun z=>gncActualRadialQuadratic (f1 z) (h2 z) (h3 z) (g22 z) (g23 z) (g33 z)
  let A := fun z=>chartPartial (h j) z i+chartPartial (h i) z j+
    X z*gncActualConnectionLowerTerm g z 2 i j+Y z*gncActualConnectionLowerTerm g z 3 i j
  let B := fun z=>Z z*chartPartial (fun u=>g u i j) z 1
  have lower (u:SpaceTimeModel→ℝ) (H:gncActualTimeFlatOrder O (n+1) u) :
      gncActualTimeFlatOrder O n u := gnc_actual_time_flat_weakens u O n (n+1) (Nat.le_succ _) H
  obtain ⟨Xs,Ys⟩ := gnc_actual_time_flat_inverse_shift_coefficients O o (n+1) h2 h3 g22 g23 g33
    N H2 H3 G22 G23 G33
  have Zs : gncActualTimeFlatOrder O n Z := by
    unfold Z gncActualRadialQuadratic
    convert gnc_actual_time_flat_sub _ _ O o n
      (gnc_actual_time_flat_sub _ _ O o n
        (gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n (-1)) F1)
        (gnc_actual_time_flat_mul _ _ O o n (lower _ H2) (lower _ Xs)))
      (gnc_actual_time_flat_mul _ _ O o n (lower _ H3) (lower _ Ys)) using 1
    funext z
    simp
  have qtime (a:Ix4) (ha:gncScreenSlot a) : gncActualTimeFlatOrder O (n+1) (h a) := by
    rcases ha with rfl|rfl
    · simpa [h] using H2
    · simpa [h] using H3
  have qi (a b:Ix4) (ha:gncScreenSlot a) (hb:gncScreenSlot b) :
      gncActualTimeFlatOrder O (n+1) (fun z=>g z a b) := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact G22
    · exact G23
    · exact G23
    · exact G33
  have deriv (u:SpaceTimeModel→ℝ) (H:gncActualTimeFlatOrder O (n+1) u)
      (k:Ix4) (hk:gncScreenSlot k) :
      gncActualTimeFlatOrder O (n+1) (fun z=>chartPartial u z k) := by
    have J:k≠1 := by rcases hk with rfl|rfl <;> decide
    exact gnc_actual_time_flat_coordinate_derivative u O o (n+1) k H (n+1)
      (by simp only [ite_eq_right J,le_refl])
  have L (a:Ix4) (ha:gncScreenSlot a) :
      gncActualTimeFlatOrder O (n+1) (fun z=>gncActualConnectionLowerTerm g z a i j) :=
    gnc_actual_time_flat_sub _ _ O o (n+1)
      (gnc_actual_time_flat_add _ _ O o (n+1)
        (deriv _ (qi a j ha hj) i hi) (deriv _ (qi a i ha hi) j hj))
      (deriv _ (qi i j hi hj) a ha)
  have As : gncActualTimeFlatOrder O (n+1) A :=
    gnc_actual_time_flat_add _ _ O o (n+1)
      (gnc_actual_time_flat_add _ _ O o (n+1)
        (gnc_actual_time_flat_add _ _ O o (n+1)
          (deriv _ (qtime j hj) i hi) (deriv _ (qtime i hi) j hj))
        (gnc_actual_time_flat_mul _ _ O o (n+1) Xs (L 2 (Or.inl rfl))))
      (gnc_actual_time_flat_mul _ _ O o (n+1) Ys (L 3 (Or.inr rfl)))
  have Bs : gncActualTimeFlatOrder O n B :=
    gnc_actual_time_flat_mul _ _ O o n Zs
      (gnc_actual_time_flat_coordinate_derivative _ O o (n+1) 1 (qi i j hi hj) n (by simp))
  have R1 := gnc_actual_time_flat_radial_factor O o (n+1) A As
  have R2 := gnc_actual_time_flat_radial_factor O o (n+1) _
    (gnc_actual_time_flat_radial_factor O o n B Bs)
  have E : gncTrueAngularRadialConnectionRemainder κ f1 h2 h3 g22 g23 g33 i j=
      (fun z=>axisRead 1 z*A z-axisRead 1 z*(axisRead 1 z*B z)) := by
    funext z
    unfold gncTrueAngularRadialConnectionRemainder A B Z X Y h g
    dsimp only
    ring
  rw [E]
  exact gnc_actual_time_flat_sub _ _ O o (n+2) R1 R2

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_angular_radial_Gamma_time_remainder_one_higher