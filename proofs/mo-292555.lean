import OMAStatements.S_mo_292555

/-!
# Pullback stability of `L`-inverted morphisms under a right calculus of fractions
-/

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_292555.main := by
  intro A B _ _ _ L _ _ _ _ _ X Y Z s m hs
  let W := (MorphismProperty.isomorphisms B).inverseImage L
  obtain ⟨ψ, hψ⟩ := ({ f := m, s := s, hs := hs } : W.LeftFraction Y X).exists_rightFraction
  dsimp at hψ
  let t : ψ.X' ⟶ pullback s m := pullback.lift ψ.f ψ.s hψ.symm
  obtain ⟨ω, hω⟩ :=
    ({ f := pullback.snd s m, s := ψ.s, hs := ψ.hs } : W.LeftFraction _ _).exists_rightFraction
  dsimp at hω
  have heq : (ω.s ≫ pullback.fst s m) ≫ s = ((ω.f ≫ t) ≫ pullback.fst s m) ≫ s := by
    simp [t, pullback.condition, pullback.lift_snd_assoc, reassoc_of% hω, hψ]
  obtain ⟨_, u, hu, huq⟩ := MorphismProperty.HasRightCalculusOfFractions.ext _ _ s (W := W) hs heq
  have hmaps : u ≫ ω.s = u ≫ ω.f ≫ t :=
    pullback.hom_ext (by simpa using huq) (by simp [t, hω, pullback.lift_snd])
  have : IsIso (L.map ψ.s) := ψ.hs
  have : IsIso (L.map u) := hu
  have : IsIso (L.map ω.s) := ω.hs
  have hLt : L.map ω.s = L.map ω.f ≫ L.map t :=
    (cancel_epi (L.map u)).1 (by simpa only [← L.map_comp, Category.assoc] using congrArg L.map hmaps)
  refine ⟨⟨inv (L.map ψ.s) ≫ L.map t, ?_, ?_⟩⟩
  · apply (cancel_epi (L.map ω.s)).1
    have hpwL : L.map ω.s ≫ L.map (pullback.snd s m) = L.map ω.f ≫ L.map ψ.s := by
      simpa only [← L.map_comp] using congrArg L.map hω
    simp [reassoc_of% hpwL, ← hLt]
  · rw [Category.assoc, ← L.map_comp, pullback.lift_snd, IsIso.inv_hom_id]
