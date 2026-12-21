def s : String := "abc"
def t : String := "a longer string literal"
def n : ℕ := 1234567890
def m : ℕ := 0xFF + 0b1010 + 1_000
def c : Char := 'x'
def r : String := r#"raw "quoted" text"#
def q : Float := 1.5e-3
def i (k : ℕ) : String := s!"k = {k + 1}!"
